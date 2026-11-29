"""Rebuild and recursively check the ordinary-HoTT source bundle and its public clients."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
from pathlib import Path
import hashlib
from functools import lru_cache
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + '\n')


def swap_state():
    stats = Path('/proc/vmstat').read_text().splitlines()
    return {k: int(v) for k, v in (line.split() for line in stats) if k in {'pswpin', 'pswpout'}}


def monitor(stop, peaks, samples):
    """Sum every member's RSS over the live child tree. Shared pages can count twice."""
    while not stop.is_set():
        rows = {}
        for item in Path('/proc').iterdir():
            if not item.name.isdigit():
                continue
            try:
                fields = {}
                for line in (item / 'status').read_text().splitlines():
                    key, _, value = line.partition(':')
                    if key in {'PPid', 'VmRSS', 'VmSwap'}:
                        fields[key] = int(value.split()[0])
                rows[int(item.name)] = fields
            except (FileNotFoundError, PermissionError, ProcessLookupError):
                continue
        seen, active = set(), {os.getpid()}
        while active:
            seen.update(active)
            active = {pid for pid, r in rows.items() if r['PPid'] in active} - seen
        rss = sum(rows[p].get('VmRSS', 0) for p in seen if p in rows)
        swap = sum(rows[p].get('VmSwap', 0) for p in seen if p in rows)
        peaks['rss_kib'] = max(peaks['rss_kib'], rss)
        peaks['swap_kib'] = max(peaks['swap_kib'], swap)
        print(f'{time.monotonic():.3f},{len(seen)},{rss},{swap}', file=samples, flush=True)
        stop.wait(.2)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--jobs', type=int, choices=range(1, 9), default=3)
    cli.add_argument('--work-parent', type=Path, default=Path.cwd())
    args = cli.parse_args()
    bundle = Path(__file__).resolve().parent
    manifest = json.loads((bundle / 'proofs.json').read_text())
    found = {str(p.relative_to(bundle)) for d in ('hott', 'project', 'client') for p in (bundle / d).rglob('*.v')}
    if found != set(manifest):
        raise ValueError('Gallina source inventory differs from the package manifest')
    fresh = Path(tempfile.mkdtemp(prefix='ordinary-hopf-', dir=args.work_parent.resolve()))
    print(f'Fresh build: {fresh}', flush=True)
    logs = fresh / 'logs'
    logs.mkdir()
    for name, expected in manifest.items():
        if digest(bundle / name) != expected:
            raise ValueError('Source hash mismatch: ' + name)
        target = fresh / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(bundle / name, target)
    rocq = Path(os.environ.get('ROCQ') or shutil.which('rocq') or 'rocq').resolve()
    env = {k: v for k, v in os.environ.items() if k not in {'COQPATH', 'ROCQPATH', 'COQLIB', 'ROCQ_LIB'}}
    prefix = rocq.parent.parent
    if (prefix / 'lib/stublibs').is_dir():
        env['CAML_LD_LIBRARY_PATH'] = str(prefix / 'lib/stublibs')
    env['PATH'] = str(rocq.parent) + os.pathsep + env.get('PATH', '')
    roots = ['-R', 'hott', 'HoTT', '-Q', 'project', 'SyntheticHopf']
    version = subprocess.check_output([rocq, '--version'], env=env, text=True).strip()
    if '9.0.1' not in version:
        raise ValueError('Requires pinned Rocq 9.0.1, got ' + version)
    profile_path = bundle / 'build-profile.json'
    profile = json.loads(profile_path.read_text()) if profile_path.exists() else {
        'scope':'real case and retained real-reader comparisons',
        'targets':['OrdinaryFiniteRealHopf','OrdinarySetReaderNaturality','OrdinarySetReaderTruncation'],
        'clients':['client/OrdinaryFiniteRealClient.v']}
    expected_targets = profile['targets']
    clients = profile['clients']
    sources = sorted(set(manifest) - set(clients))
    commands = {}
    metadata = {'scope': profile['scope'], 'jobs': args.jobs,
                'toolchain_installation': 'preinstalled, excluded', 'rocq': str(rocq),
                'version': version, 'compiler_files': {}, 'manifest_sha256': digest(bundle / 'proofs.json'),
                'start_utc': datetime.now(timezone.utc).isoformat(), 'swap_counters_initial': swap_state(),
                'initial_meminfo': Path('/proc/meminfo').read_text(), 'commands': commands}
    for name in [rocq, rocq.parent / 'rocqchk', prefix / 'lib/rocq-runtime/rocqworker']:
        metadata['compiler_files'][str(name)] = digest(name)
        if digest(name) != json.loads((bundle / 'compiler-pins.json').read_text())[name.name]:
            raise ValueError('Compiler binary hash mismatch: ' + str(name))
    peaks = {'rss_kib': 0, 'swap_kib': 0}
    stop = threading.Event()
    start = time.monotonic()
    samples = (logs / 'resources.csv').open('w')
    print('monotonic_seconds,processes,aggregate_rss_kib,aggregate_swap_kib', file=samples)
    watcher = threading.Thread(target=monitor, args=(stop, peaks, samples), daemon=True)
    watcher.start()

    def run(label, command, logfile):
        now = time.monotonic()
        with (logs / logfile).open('w') as stream:
            result = subprocess.run([str(rocq), *command], cwd=fresh, env=env, stdout=stream, stderr=subprocess.STDOUT)
        commands[label] = {'command': [str(rocq), *command], 'start': now - start,
                           'seconds': time.monotonic() - now, 'exit': result.returncode,
                           'log': logfile, 'log_sha256': digest(logs / logfile)}
        if result.returncode != 0:
            raise RuntimeError(f'{label} returned {result.returncode}; see {logs / logfile}')

    try:
        run('dependency scan', ['dep', *roots, *sources, *clients], 'dependencies.log')
        graph = {}
        for line in (logs / 'dependencies.log').read_text().splitlines():
            if ': ' not in line or not line.split()[0].endswith('.vo'):
                continue
            lhs, rhs = line.split(': ', 1)
            source = lhs.split()[0][:-3] + '.v'
            deps = {dep[:-3] + '.v' for dep in rhs.split() if dep.endswith('.vo')}
            if not deps.issubset(manifest):
                raise ValueError(f'{source}: dependency outside packaged source roots: {deps - set(manifest)}')
            graph[source] = deps
        if set(graph) != set(manifest):
            raise ValueError('Dependency scanner did not account for all distributed sources')
        reachable = set()
        frontier = [*clients, *['project/' + t.replace('.', '/') + '.v' for t in expected_targets]]
        while frontier:
            leaf = frontier.pop()
            if leaf not in reachable:
                reachable.add(leaf)
                frontier.extend(graph[leaf])
        if reachable != set(manifest):
            raise ValueError('Packaged source set differs from closure of public interfaces')
        write_json(logs / 'dependencies.json', {k: sorted(v) for k, v in graph.items()})
        estimates_file = bundle / 'scheduling-estimates.json'
        if estimates_file.exists():
            estimates = json.loads(estimates_file.read_text())
            users = {name: [] for name in graph}
            for name, dependencies in graph.items():
                for dep in dependencies:
                    users[dep].append(name)

            @lru_cache(maxsize=None)
            def downstream_cost(name):
                return estimates.get(name, 1) + max((downstream_cost(u) for u in users[name]), default=0)

            sources.sort(key=lambda name: (-downstream_cost(name), name))
            write_json(logs / 'scheduling-order.json', sources)
        flags = ['compile', '-q', '-time', '-noinit', '-indices-matter', '-disallow-sprop', *roots]
        done = set()
        running = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(done) < len(sources):
                for name in sources:
                    if len(running) >= args.jobs:
                        break
                    if name not in done and name not in running.values() and graph[name] <= done:
                        entry = pool.submit(run, name, [*flags, name], name.replace('/', '-') + '.log')
                        running[entry] = name
                if not running:
                    raise ValueError('Cannot find an executable dependency order')
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for task in finished:
                    task.result()
                    done.add(running.pop(task))
        for client in clients:
            filename = 'external-' + Path(client).stem + '.log'
            run(client, [*flags, '-Q', 'client', 'Independent', client], filename)
        run('recursive kernel validation', ['check', '-indices-matter', '-o', *roots, '-Q', 'client', 'Independent',
            *['Independent.' + Path(c).stem for c in clients], *['SyntheticHopf.' + t for t in expected_targets]], 'kernel.log')
        trace = (logs / 'kernel.log').read_text()
        if 'Modules were successfully checked' not in trace:
            raise ValueError('Missing successful recursive kernel validation')
        closure = {}
        for obj in re.findall(r'\bintern ([^\s]+\.vo)\s', trace):
            path = (fresh / obj).resolve()
            name = str(path.with_suffix('.v').relative_to(fresh))
            if name not in manifest or digest(fresh / name) != manifest[name]:
                raise ValueError('Unmatched source for loaded kernel object ' + obj)
            closure[name] = digest(path)
        if set(closure) != set(manifest):
            raise ValueError('Actual checked source closure differs from package inventory')
        write_json(logs / 'kernel-closure.json', closure)
        audit = [sys.executable, str(bundle / 'audit_rocq_real.py'), str(bundle),
                 str(logs / 'kernel.log'), str(logs / 'source-audit.json')]
        now = time.monotonic()
        with (logs / 'audit.log').open('w') as stream:
            proc = subprocess.run(audit, stdout=stream, stderr=subprocess.STDOUT, env=env)
        commands['source audit'] = {'command': audit, 'start': now - start, 'seconds': time.monotonic() - now,
                                    'exit': proc.returncode, 'log_sha256': digest(logs / 'audit.log')}
        if proc.returncode:
            raise ValueError('Source trust-boundary inventory failed')
        allowed = {'Funext', 'Univalence', 'Univalence_implies_Funext', 'isequiv_equiv_path',
                   'isequiv_apD10', 'istrunc_truncation', 'GraphQuotient.GraphQuotient.gqglue',
                   'GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue'}
        metadata['endpoint_assumptions'] = {}
        for client in clients:
            client_log = logs / ('external-' + Path(client).stem + '.log')
            reports = []
            for block in re.finditer(r'^(?:Axioms:\n(.*?)|Closed under the global context\n)'
                                     r'(?=Chars (\d+) - (\d+) \[Print)', client_log.read_text(), re.M | re.S):
                command = (fresh / client).read_bytes()[int(block[2]):int(block[3])].decode().strip()
                axioms = set(re.findall(r'^([A-Za-z_][\w.]*)\s+:', block[1] or '', re.M))
                if not command.startswith('Print Assumptions ') or axioms - allowed:
                    raise ValueError(f'Unapproved external assumption report for {command}: {axioms - allowed}')
                reports.append({'command': command, 'axioms': sorted(axioms)})
            if len(reports) < profile.get('minimum_assumption_reports', 1):
                raise ValueError('Missing external client assumption reports for ' + client)
            if 'expected_assumption_reports' in profile:
                expected = [f'Print Assumptions {name}.' for name in profile['expected_assumption_reports']]
                if [entry['command'] for entry in reports] != expected:
                    raise ValueError('External assumption commands differ from the required declarations')
            observed = {a for report in reports for a in report['axioms']}
            if observed != allowed:
                raise ValueError(client + ' assumptions differ from documented principles: ' + str(observed ^ allowed))
            metadata['endpoint_assumptions'][client] = reports
        metadata['status'] = 'passed'
    except BaseException as error:
        metadata.update(status='failed', error=str(error))
        raise
    finally:
        stop.set()
        watcher.join()
        samples.close()
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        metadata.update(seconds=time.monotonic() - start, children_user_seconds=usage.ru_utime,
                        children_system_seconds=usage.ru_stime, resource_sample_period_seconds=.2,
                        sampled_aggregate=peaks, swap_counters_final=swap_state(),
                        under_two_hours=time.monotonic() - start < 7200)
        if profile.get('acceptance_build'):
            metadata['proof_validation'] = metadata['status']
            metadata['time_limit_seconds'] = profile['time_limit_seconds']
            metadata['acceptance'] = ('passed' if metadata['status'] == 'passed'
                                      and metadata['seconds'] < profile['time_limit_seconds'] else 'failed')
        write_json(logs / 'receipt.json', metadata)
        print(metadata.get('acceptance', metadata['status']), f"{metadata['seconds']:.3f} seconds", logs / 'receipt.json', flush=True)

    if metadata.get('acceptance') == 'failed':
        raise SystemExit(2)


if __name__ == '__main__':
    main()
