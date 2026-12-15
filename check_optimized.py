#!/usr/bin/env python3
"""Check modified sources with the pinned safe Cubical compiler; keep new evidence separately."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time

PIN = 'bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49'
CUBICAL_COMMIT = 'c37782bb4e382dc41035e0970409a0c17b55e6ce'
SCOPES = {
    'grid': ('grid/core/cubical/agda', ['src', 'dependencies/cubical', 'client'],
             ['client/Hopf/Tests/Spheres/HopfSpheresClient.agda']),
    'bs3': ('bs3/agda', ['project', 'cubical', 'client'],
            ['client/DeloopingHopfClient.agda', 'client/Selected059Client.agda', 'client/SelectedHopfClient.agda',
             'client/ThirdProjectionClient.agda']),
    'hio': ('grid/hopf-invariant-one', ['project', 'cubical', 'client'],
            ['client/SphericalDimensionClient.agda']),
    'comparisons': ('grid/core/cubical/agda', ['src', 'dependencies/cubical', 'client'],
                    ['client/AllHopfComparisons.agda']),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(root, includes):
    paths = {p for name in includes for p in (root / name).rglob('*')
             if p.is_file() and '_build' not in p.parts
             and (p.suffix in {'.agda', '.lagda', '.agda-lib'} or '.lagda.' in p.name)}
    # The uniform project's library file lives above src. Keep it in both
    # the fresh snapshot and its source/configuration guard.
    paths.update(root.glob('*.agda-lib'))
    return {str(p.relative_to(root)): {'sha256': sha(p), 'bytes': p.stat().st_size}
            for p in sorted(paths)}


def scope_path(root, shared, name):
    """Resolve the shared/ inventory prefix without putting it in the branch tree."""
    path = Path(name)
    if path.parts[0] == 'shared':
        if shared is None:
            raise SystemExit('This scope has no shared source package')
        return shared / path.relative_to('shared')
    return root / path


def scope_includes(includes, shared):
    return includes + (['shared/src'] if shared is not None else [])


def scope_inventory(root, includes, shared):
    sources = inventory(root, includes)
    if shared is not None:
        for name, metadata in inventory(shared, ['src']).items():
            target = 'shared/' + name
            if target in sources:
                raise SystemExit(f'Shared source inventory collision: {target}')
            sources[target] = metadata
    return dict(sorted(sources.items()))


def write_json(path, value):
    temporary = path.with_suffix('.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def stage_comparisons(repo, source, destination, cubical_root, clean, shared):
    """Overlay exact supplement sources and pinned library additions on one grid snapshot."""
    pin_path = Path(__file__).with_name('comparison-cubical-pins.json')
    pins = json.loads(pin_path.read_text())
    if pins.get('cubical_commit') != CUBICAL_COMMIT or len(pins.get('files', {})) != 33:
        raise SystemExit('Comparison Cubical pin manifest has the wrong commit or file count')
    includes = SCOPES['grid'][1]
    sources = scope_inventory(source, includes, shared)
    expected_configs = {'synthetic-hopf.agda-lib', 'dependencies/cubical/cubical.agda-lib',
                        'shared/synthetic-hopf-shared.agda-lib'}
    configs = {name for name in sources if name.endswith('.agda-lib')}
    if configs != expected_configs or set(pins.get('configs', {})) != expected_configs:
        raise SystemExit('Comparison staging requires exactly the native grid library configurations')
    if any(sources[name]['sha256'] != pins['configs'][name] for name in configs):
        raise SystemExit('Native grid library configuration differs from the comparison pin manifest')
    origins, interfaces, modules = {}, {}, {}

    def copy_file(path, name, kind, expected=None):
        actual = {'sha256': sha(path), 'bytes': path.stat().st_size}
        if expected is not None and actual != expected:
            raise SystemExit(f'Source hash/size mismatch: {path}')
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
        if sha(target) != actual['sha256']:
            raise SystemExit(f'Source changed during staging: {path}')
        entry = dict(actual, origin=str(path.resolve()), kind=kind)
        (interfaces if kind == 'core-interface' else origins)[name] = entry

    def register(name):
        if name.endswith('.agda-lib'):
            return
        relative = next((Path(name).relative_to(i) for i in scope_includes(includes, shared)
                         if Path(name).is_relative_to(i)), None)
        if relative is None:
            raise SystemExit(f'Source is outside comparison include roots: {name}')
        module = re.sub(r'\.(?:agda|lagda(?:\.[^.]+)?)$', '', relative.as_posix())
        if module in modules:
            raise SystemExit(f'Comparison module collision: {name} and {modules[module]}')
        modules[module] = name

    for name, expected in sources.items():
        register(name)
        copy_file(scope_path(source, shared, name), name, 'accepted-grid', expected)
    if not clean:
        for root, prefix in ((source, ''), (shared, 'shared/')):
            for path in sorted(root.rglob('*.agdai')):
                copy_file(path, prefix + str(path.relative_to(root)), 'core-interface')

    # Reuse the repository's Cubical subsets. Only the pinned files are copied.
    candidates = [source / 'dependencies/cubical',
                  repo / 'grid/hopf-invariant-one/cubical', repo / 'bs3/agda/cubical',
                  repo / 'bs3/supplements/lower-agda/cubical', repo / 'stable-stems/vendor']
    if cubical_root is not None:
        candidates.append(cubical_root.resolve(strict=True))
    missing = []
    for relative, expected in pins['files'].items():
        path = Path(relative)
        if (path.is_absolute() or '..' in path.parts or path.parts[0] != 'Cubical'
                or path.suffix != '.agda' or not re.fullmatch('[0-9a-f]{64}', expected['sha256'])):
            raise SystemExit(f'Invalid path or hash in comparison pin manifest: {relative}')
        name = 'dependencies/cubical/' + relative
        if name in sources:
            if sources[name] != expected:
                raise SystemExit(f'Existing grid Cubical source differs from its pin: {relative}')
            continue
        origin = next((root / relative for root in candidates if (root / relative).is_file()), None)
        if origin is None:
            missing.append(relative)
            continue
        register(name)
        copy_file(origin, name, 'pinned-cubical-extra', expected)
    if missing:
        raise SystemExit('Missing pinned comparison dependencies; pass --cubical-root for commit '
                         + CUBICAL_COMMIT + ':\n' + '\n'.join(missing))

    for relative in ('submitted/positive', 'supplement/src', 'supplement/client'):
        root = repo / 'grid/cubical-comparisons' / relative
        if not root.is_dir():
            raise SystemExit(f'Missing comparison source root: {root}')
        for name, expected in inventory(root, ['.']).items():
            if not name.endswith('.agda'):
                raise SystemExit(f'Unexpected comparison source or library configuration: {root / name}')
            path = root / name
            module = re.search(r'^module\s+(\S+)', path.read_text(), re.M)
            if module is None or module.group(1) != name[:-5].replace('/', '.'):
                raise SystemExit(f'Comparison source module does not match its path: {path}')
            target = 'client/' + name
            register(target)
            copy_file(path, target, 'comparison-' + relative, expected)
    staged = scope_inventory(destination, includes, destination / 'shared')
    if staged != {name: {k: entry[k] for k in ('sha256', 'bytes')}
                  for name, entry in origins.items()}:
        raise SystemExit('Comparison snapshot does not match its complete source-origin inventory')
    return {'cubical_commit': CUBICAL_COMMIT, 'pin_manifest_sha256': sha(pin_path),
            'sources': origins, 'copied_core_interfaces': interfaces}


def resolve_target(source, includes, target, shared=None):
    value = target if '.agda' in target or '.lagda' in target else target.replace('.', '/') + '.agda'
    roots = [scope_path(source, shared, i) for i in scope_includes(includes, shared)]
    candidates = [scope_path(source, shared, value)] + [root / value for root in roots]
    # Keep branch-relative target paths usable after their module moves to shared/src.
    if shared is not None and Path(value).is_relative_to(includes[0]):
        candidates.append(shared / 'src' / Path(value).relative_to(includes[0]))
    matches = {p.resolve() for p in candidates if p.is_file()}
    if len(matches) != 1:
        raise SystemExit('Target is missing or ambiguous in this scope')
    path = matches.pop()
    if not any(path.is_relative_to(root.resolve()) for root in roots):
        raise SystemExit('Target must belong to a declared source include directory')
    if shared is not None and path.is_relative_to(shared.resolve()):
        return 'shared/' + str(path.relative_to(shared.resolve()))
    return str(path.relative_to(source))


def cubical_audit(root, sources, includes, shared=None):
    configs = {p: ' '.join(re.findall(r'^flags:\s*(.*)$', scope_path(root, shared, p).read_text(), re.M)).split()
               for p in sources if p.endswith('.agda-lib')}
    files = [p for p in sources if p.endswith('.agda')
             and any(Path(p).is_relative_to(i) for i in (includes[0], 'client', 'shared/src'))]
    missing = []
    for name in files:
        path = scope_path(root, shared, name)
        flags = ' '.join(re.findall(r'\{-#\s*OPTIONS\s+(.*?)#-\}', path.read_text(), re.S)).split()
        applicable = [p for p in configs if scope_path(root, shared, p).parent in path.parents]
        if applicable:
            flags += configs[max(applicable, key=lambda p: len(Path(p).parts))]
        if not {'--cubical', '--cubical=full'}.intersection(flags):
            missing.append(name)
    return {'project_and_client_files': len(files), 'all_declare_full_cubical': not missing,
            'missing_declarations': missing, 'library_flags': configs, 'safe_enforced_by_cli': True}


def wait_child(proc, timeout):
    """Use exact-child accounting even when this driver follows another process."""
    deadline, reason, sent = time.monotonic() + timeout, None, False
    while True:
        try:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                proc.returncode = os.waitstatus_to_exitcode(status)
                return proc.returncode, reason or ('error' if proc.returncode else 'checked'), usage
            if time.monotonic() >= deadline:
                reason = reason or 'timeout'
                try:
                    os.killpg(proc.pid, signal.SIGKILL if sent else signal.SIGTERM)
                except ProcessLookupError:
                    pass
                sent, deadline = True, time.monotonic() + 5
            time.sleep(0.05)
        except KeyboardInterrupt:
            reason, deadline = 'interrupted', time.monotonic()


def main():
    here = Path(__file__).resolve().parent
    default_repo = next((p for p in (here, *here.parents) if (p / 'grid').is_dir()), here / 'repo')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=default_repo)
    parser.add_argument('--runtime', type=Path, default=os.environ.get('AGDA_RUNTIME'))
    parser.add_argument('--cubical-root', type=Path,
                        help='Comparisons only: source tree supplying missing Cubical files; each is hash-pinned')
    parser.add_argument('--scope', choices=SCOPES, required=True)
    parser.add_argument('--target', help='One scope-relative source path or module name; overrides public clients')
    parser.add_argument('--timeout', type=float, default=300, help='Total checking budget in seconds, across selected clients')
    parser.add_argument('--heap', type=int, default=4096, help='Maximum GHC heap in MiB; process RSS may differ')
    parser.add_argument('--compact', action='store_true', help='Use GHC compacting collection to limit copying-GC memory overhead')
    parser.add_argument('--clean', action='store_true', help='Stage source-only project, Cubical, and compiler data; no interfaces')
    parser.add_argument('--runs', type=Path, help='Parent directory for new run directories')
    args = parser.parse_args()
    if args.cubical_root is not None and args.scope != 'comparisons':
        parser.error('--cubical-root is only used by --scope comparisons')
    if not args.runtime or args.timeout <= 0 or args.heap <= 0:
        parser.error('set --runtime or AGDA_RUNTIME, and positive timeout and heap limits')
    runtime = args.runtime.resolve(strict=True)
    compiler, data = runtime / 'agda', runtime / 'data'
    if not compiler.is_file() or not data.is_dir() or sha(compiler) != PIN:
        parser.error('runtime data is missing or compiler SHA-256 does not match v2.9.0-rc3')
    repo = args.repo.resolve(strict=True)
    relative_root, includes, targets = SCOPES[args.scope]
    source = (repo / relative_root).resolve(strict=True)
    shared = ((repo / 'grid/shared').resolve(strict=True)
              if args.scope in {'grid', 'hio', 'comparisons'} else None)
    if args.target and args.scope != 'comparisons':
        targets = [resolve_target(source, includes, args.target, shared)]
    sources = scope_inventory(source, includes, shared)
    modes = cubical_audit(source, sources, includes, shared)
    if not modes['all_declare_full_cubical']:
        parser.error('some project/client sources do not declare full Cubical; inspect source/config options')
    runs = (args.runs or repo.parent / 'optimized-runs').resolve()
    runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix=args.scope + '-', dir=runs))
    project, runtime_data = source, data
    comparison_origins = None
    if args.scope == 'comparisons':
        project = run / 'source'
        comparison_origins = stage_comparisons(repo, source, project, args.cubical_root, args.clean, shared)
        shared = project / 'shared'
        sources = scope_inventory(project, includes, shared)
        modes = cubical_audit(project, sources, includes, shared)
        if not modes['all_declare_full_cubical']:
            raise SystemExit('Some staged comparison sources do not declare full Cubical mode')
        if args.target:
            targets = [resolve_target(project, includes, args.target, shared)]
        write_json(run / 'source-origins.json', comparison_origins)
        pin_copy = run / 'comparison-cubical-pins.json'
        shutil.copy2(Path(__file__).with_name(pin_copy.name), pin_copy)
        if sha(pin_copy) != comparison_origins['pin_manifest_sha256']:
            raise SystemExit('Comparison pin manifest changed during staging')
    elif args.clean:
        project = run / 'source'
        for name in sources:
            destination = project / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(scope_path(source, shared, name), destination)
        if shared is not None:
            shared = project / 'shared'
    if args.clean:
        runtime_data = run / 'runtime-data'
        shutil.copytree(data, runtime_data, ignore=shutil.ignore_patterns('*.agdai', '_build'))
    interface_roots = [project, runtime_data] + ([shared] if shared is not None else [])
    initial_interfaces = len({p.resolve() for root in interface_roots for p in root.rglob('*.agdai')})
    if args.clean and initial_interfaces:
        raise SystemExit('Fresh staging unexpectedly contains interfaces')
    write_json(run / 'sources.json', sources)
    builtin_sources = inventory(runtime_data, ['agda'])
    write_json(run / 'compiler-data-sources.json', builtin_sources)
    libraries = run / 'libraries'
    libraries.write_text(''.join(str(scope_path(project, shared, p)) + '\n'
                                 for p in sources if p.endswith('.agda-lib')))
    env = dict(os.environ, XDG_DATA_HOME=str(runtime_data))
    for key in ('AGDA_DIR', 'AGDA_DATA', 'AGDA_DATADIR', 'Agda_datadir'):
        env.pop(key, None)
    actual_data = Path(subprocess.check_output([str(compiler), '--print-agda-data-dir'], env=env, text=True).strip())
    if actual_data.resolve() != (runtime_data / 'agda/2.9.0').resolve():
        raise SystemExit('Compiler resolved a different data directory; no check was started')
    receipt = {
        'scope': args.scope, 'public_clients': args.target is None, 'selected_targets': targets,
        'repository': str(repo), 'source_root': str(project), 'run_directory': str(run),
        'shared_source_root': str(shared) if shared is not None else None,
        'source_inventory_paths': 'shared/ resolves under shared_source_root; all other paths under source_root',
        'compiler_release': 'v2.9.0-rc3', 'compiler_sha256': PIN,
        'driver_sha256': sha(Path(__file__)), 'compiler_data_directory': str(actual_data),
        'sources_sha256': sha(run / 'sources.json'),
        'compiler_data_sources_sha256': sha(run / 'compiler-data-sources.json'),
        'mode': ('cold project, Cubical and compiler builtins' if args.clean else
                 'comparison snapshot; core/builtin interfaces may be reused' if comparison_origins else
                 'existing interfaces may be reused'),
        'initial_interface_count': initial_interfaces, 'timeout_seconds': args.timeout,
        'heap_limit_mib': args.heap, 'compacting_gc': args.compact, 'concurrent_compilers': 1,
        'cubical_mode': 'project source pragmas and pinned library flags; no global Glue flag on compiler builtins',
        'language_audit': modes,
        'environment': {'XDG_DATA_HOME': str(runtime_data)}, 'checks': [], 'status': 'running',
    }
    if comparison_origins is not None:
        receipt['source_origins_sha256'] = sha(run / 'source-origins.json')
        receipt['comparison_pin_manifest_sha256'] = comparison_origins['pin_manifest_sha256']
        receipt['comparison_cubical_commit'] = CUBICAL_COMMIT
        receipt['copied_core_interfaces'] = len(comparison_origins['copied_core_interfaces'])
    write_json(run / 'receipt.json', receipt)
    print(json.dumps({'run_directory': str(run), 'mode': receipt['mode']}), flush=True)
    start = time.perf_counter()
    for index, name in enumerate(targets):
        remaining = args.timeout - (time.perf_counter() - start)
        if remaining <= 0:
            receipt['status'] = 'timeout'
            break
        label = f'{index + 1:02d}-' + Path(name).stem
        log, graph = run / (label + '.log'), run / (label + '.dot')
        # A global --cubical breaks cold no-glue builtins in the pinned release.
        # Project/library pragmas select full Cubical without changing those builtins.
        command = [str(compiler), '--safe', '--guardedness', '--no-default-libraries',
                   '--library-file=' + str(libraries)]
        for include in scope_includes(includes, shared):
            command.extend(['-i', str(scope_path(project, shared, include))])
        command.extend(['--dependency-graph=' + str(graph), str(scope_path(project, shared, name)),
                        '+RTS', '-N1', '-A16M'])
        if args.compact:
            command.append('-c')
        command.extend([f'-M{args.heap}M', '-s', '-RTS'])
        print('Checking ' + name, flush=True)
        before = time.perf_counter()
        with log.open('w') as stream:
            proc = subprocess.Popen(command, cwd=project, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, start_new_session=True)
            code, reason, usage = wait_child(proc, remaining)
        check = {'target': name, 'target_sha256': sha(scope_path(project, shared, name)), 'argv': command,
                 'exit_code': code, 'outcome': reason, 'wall_seconds': round(time.perf_counter() - before, 6),
                 'user_seconds': usage.ru_utime, 'system_seconds': usage.ru_stime,
                 'peak_rss_kib': usage.ru_maxrss,
                 'checking_lines': len(re.findall(r'^\s*Checking ', log.read_text(errors='replace'), re.M)),
                 'log': str(log), 'log_sha256': sha(log), 'dependency_graph': str(graph) if graph.exists() else None}
        receipt['checks'].append(check)
        receipt['status'] = reason
        write_json(run / 'receipt.json', receipt)
        print(json.dumps({k: check[k] for k in ('target', 'outcome', 'wall_seconds', 'checking_lines')}), flush=True)
        if reason != 'checked':
            break
    receipt.update({'wall_seconds': time.perf_counter() - start,
                    'user_seconds': sum(c['user_seconds'] for c in receipt['checks']),
                    'system_seconds': sum(c['system_seconds'] for c in receipt['checks']),
                    'peak_rss_kib': max((c['peak_rss_kib'] for c in receipt['checks']), default=0),
                    'peak_rss_method': 'Maximum exact compiler-child wait4 RSS; checks are sequential',
                    'sources_unchanged': scope_inventory(project, includes, shared) == sources,
                    'compiler_data_unchanged': inventory(runtime_data, ['agda']) == builtin_sources,
                    'checking_lines': sum(c['checking_lines'] for c in receipt['checks'])})
    if not receipt['sources_unchanged'] or not receipt['compiler_data_unchanged']:
        receipt['status'] = 'sources-changed-during-check'
    elif len(receipt['checks']) == len(targets) and all(c['outcome'] == 'checked' for c in receipt['checks']):
        receipt['status'] = 'verified'
    write_json(run / 'receipt.json', receipt)
    print(json.dumps({k: receipt[k] for k in ('status', 'wall_seconds', 'peak_rss_kib', 'checking_lines', 'run_directory')}), flush=True)
    return 0 if receipt['status'] == 'verified' else (124 if receipt['status'] == 'timeout' else 1)


if __name__ == '__main__':
    raise SystemExit(main())
