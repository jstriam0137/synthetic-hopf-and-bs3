"""Check the optional manuscript add-on over a completed, source-verified ordinary four-row build."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import subprocess
import tempfile
import time


CORE_MANIFEST = 'cb44ee0c152b14ac00c8c150ed4552abfb64f210d872648066cc848d119e4eed'
CORE_CANONICAL_INVENTORY = 'cb44ee0c152b14ac00c8c150ed4552abfb64f210d872648066cc848d119e4eed'
CORE_CLIENT = 'client/HopfSpheresClient.v'
CLIENT = 'client/SupplementClient.v'
NAMESPACES = ('ChartChange', 'OctonionicIdentities', 'QuaternionicAssociativity', 'HopfAttachment')
CORE_REPORTS = ['real_hopf', 'complex_hopf', 'quaternionic_hopf', 'octonionic_hopf',
                'finite_multiplication', 'isequiv_finite_left_translation', 'isequiv_finite_right_translation', 'sphere_hspace', 'sphere_unit_coherence',
                'hopf_projection', 'hopf_meridian', 'merely_spherical_hopf_fibers']
CORE_AXIOMS = {'Funext', 'Univalence', 'Univalence_implies_Funext', 'isequiv_equiv_path',
               'isequiv_apD10', 'istrunc_truncation', 'GraphQuotient.GraphQuotient.gqglue',
               'GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue'}
OPTIONAL_AXIOMS = CORE_AXIOMS | {'Core.Trunc.istrunc_truncation', 'Trunc.istrunc_truncation',
    'HoTT.Truncations.Core.Trunc.istrunc_truncation',
    'HoTT.Colimits.GraphQuotient.GraphQuotient.gqglue',
    'HoTT.Colimits.GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue',
    'ClassifyingSpace.ClassifyingSpace.bloop', 'ClassifyingSpace.ClassifyingSpace.bloop_pp',
    'ClassifyingSpace.ClassifyingSpace.istrunc_ClassifyingSpace',
    'ClassifyingSpace.ClassifyingSpace.ClassifyingSpace_ind_beta_bloop'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def write_json(path, value):
    path.write_bytes(encoded(value))


def relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or '..' in path.parts or str(path) != name or '\\' in name:
        raise ValueError('Unexpected package path: ' + name)
    return name


def verify(path, expected):
    if digest(path) != expected:
        raise ValueError('Hash mismatch: ' + str(path))


def assumption_reports(source, log):
    data = source.read_bytes()
    reports = []
    for block in re.finditer(r'^(?:Axioms:\n(.*?)|Closed under the global context\n)'
                             r'(?=Chars (\d+) - (\d+) \[Print)', log, re.M | re.S):
        command = data[int(block[2]):int(block[3])].decode().strip()
        if not command.startswith('Print Assumptions '):
            raise ValueError('Unexpected assumption command: ' + command)
        names = re.findall(r'^([A-Za-z_][\w.]*)\s+:', block[1] or '', re.M)
        if block[1] and not names:
            raise ValueError('Cannot parse nonempty assumption list: ' + command)
        reports.append(dict(command=command, axioms=sorted(set(names))))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core', type=Path)
    parser.add_argument('--output', type=Path, help='fresh or empty evidence directory')
    args = parser.parse_args()
    core = args.core.resolve()
    package = Path(__file__).resolve().parent
    out = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='optional-manuscript-', dir=Path.cwd()))
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        raise ValueError('Evidence directory must be empty: ' + str(out))
    work = out/'work'
    work.mkdir()
    logs = out/'logs'
    logs.mkdir()
    print('EVIDENCE', out, flush=True)
    start = time.monotonic()
    meta = dict(scope='Warm validated ordinary four-row core; fresh optional sources and clients; full recursive check',
                core=str(core), staging=str(work), commands=[], status='running')
    write_json(out/'receipt.json', meta)
    try:
        prior = json.loads((core/'logs/receipt.json').read_text())
        if (prior.get('acceptance'), prior.get('proof_validation'), prior.get('manifest_sha256')) != (
                'passed', 'passed', CORE_MANIFEST):
            raise ValueError('Requires the accepted structural four-case ordinary source manifest and receipt')
        source_audit = json.loads((core/'logs/source-audit.json').read_text())['checked_sources']
        core_sources = {relative(k): v['sha256'] for k, v in source_audit.items()}
        if hashlib.sha256(encoded(core_sources)).hexdigest() != CORE_CANONICAL_INVENTORY:
            raise ValueError('Accepted Gallina source inventory does not reconstruct its pinned manifest')
        prior_objects = json.loads((core/'logs/kernel-closure.json').read_text())
        if set(prior_objects) != set(core_sources):
            raise ValueError('Core object and source inventories differ')
        prior_kernel = prior['commands']['recursive kernel validation']
        if prior_kernel['exit']:
            raise ValueError('Core recursive kernel validation failed')
        prior_log = core/'logs'/relative(prior_kernel['log'])
        verify(prior_log, prior_kernel['log_sha256'])
        meta.update(core_receipt_sha256=digest(core/'logs/receipt.json'), core_manifest_sha256=CORE_MANIFEST,
                    core_kernel_closure_sha256=digest(core/'logs/kernel-closure.json'))
        manifest_path = package/'manifest.json'
        spec = json.loads(manifest_path.read_text())
        if spec.get('requires_core_source_manifest_sha256') != CORE_MANIFEST or spec.get('client') != CLIENT:
            raise ValueError('The optional manifest specifies a different upstream release or external client')
        meta['addon_manifest_sha256'] = digest(manifest_path)
        files = {relative(k): v for k, v in spec['files'].items()}
        for name, fingerprint in files.items():
            verify(package/name, fingerprint)
        added = {name for name in files if name.endswith('.v')}
        on_disk = {str(p.relative_to(package)) for sub in ('hott-extra', 'proofs', 'client')
                   for p in (package/sub).rglob('*.v')}
        if added != on_disk or CLIENT not in added:
            raise ValueError('Optional Gallina source inventory differs')
        order = spec['build_order']
        if len(set(order)) != len(order) or set(order) - added or set(order) | {CLIENT} != added:
            raise ValueError('The supplied order differs from the optional Gallina inventory')
        if CLIENT in order and order[-1] != CLIENT:
            raise ValueError('The external optional client must follow the supplier modules')

        def staged(name):
            if name.startswith('hott-extra/'):
                return 'hott/' + name[len('hott-extra/'):]
            if name == CLIENT or any(name.startswith('proofs/' + ns + '/') for ns in NAMESPACES):
                return name
            raise ValueError('Unknown optional proof root: ' + name)

        expected = dict(core_sources)
        for name, fingerprint in core_sources.items():
            source = core/name
            verify(source, fingerprint)
            target = work/name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            old_object = source.with_suffix('.vo')
            verify(old_object, prior_objects[name])
            obj = target.with_suffix('.vo')
            # Fresh private names: avoid writes through links to originals.
            shutil.copyfile(old_object, obj)
            verify(obj, prior_objects[name])
        for name in added:
            local = staged(name)
            if local in expected:
                raise ValueError('Add-on shadows a base declaration: ' + name)
            expected[local] = files[name]
            dest = work/local
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(package/name, dest)
            verify(dest, files[name])

        executable = os.environ.get('ROCQ') or prior['rocq']
        if not Path(executable).is_file():
            executable = shutil.which('rocq')
        if not executable:
            raise ValueError('Set ROCQ to the pinned compiler executable')
        rocq = Path(executable).resolve()
        hashes = {Path(k).name: v for k, v in prior['compiler_files'].items()}
        for tool in [rocq, rocq.parent/'rocqchk', rocq.parent.parent/'lib/rocq-runtime/rocqworker']:
            verify(tool, hashes[tool.name])
        meta['compiler_files_by_basename'] = hashes
        env = {k: v for k, v in os.environ.items() if k not in {'COQPATH','ROCQPATH','COQLIB','ROCQ_LIB'}}
        env['PATH'] = str(rocq.parent) + os.pathsep + env.get('PATH','')
        if (rocq.parent.parent/'lib/stublibs').is_dir():
            env['CAML_LD_LIBRARY_PATH'] = str(rocq.parent.parent/'lib/stublibs')
        roots = ['-R', 'hott', 'HoTT', '-Q', 'project', 'SyntheticHopf']
        extensions = []
        for ns in NAMESPACES:
            (work/'proofs'/ns).mkdir(exist_ok=True, parents=True)
            extensions += ['-Q', 'proofs/' + ns, ns]
        all_roots = [*roots, *extensions, '-Q', 'client', 'Independent']
        flags = ['compile','-q','-time','-noinit','-indices-matter','-disallow-sprop']

        def run(arguments, label):
            command = [str(rocq), *arguments]
            log = logs/(label + '.log')
            begin = time.monotonic()
            with log.open('wb') as stream:
                child = subprocess.run(command, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
            elapsed = time.monotonic()-begin
            meta['commands'].append(dict(command=command, exit=child.returncode, seconds=elapsed,
                                         log='logs/' + log.name, log_sha256=digest(log)))
            write_json(out/'receipt.json', meta)
            print(label, child.returncode, round(elapsed, 3), flush=True)
            if child.returncode:
                raise RuntimeError('See ' + str(log))
            return log.read_text()

        dep_log = run(['dep', *all_roots, *sorted(expected)], 'dependencies')
        graph = {}
        for line in dep_log.splitlines():
            if ': ' in line and line.split()[0].endswith('.vo'):
                left, right = line.split(': ', 1)
                graph[left.split()[0][:-3]+'.v'] = {d[:-3]+'.v' for d in right.split() if d.endswith('.vo')}
        if set(graph) != set(expected) or any(ds - set(expected) for ds in graph.values()):
            raise ValueError('Dependency scanner did not match all staged sources')
        reachable, frontier = set(), [CORE_CLIENT, CLIENT]
        while frontier:
            name = frontier.pop()
            if name not in reachable:
                reachable.add(name)
                frontier.extend(graph[name])
        if reachable != set(expected):
            raise ValueError('Public clients do not reach all distributed sources: ' + str(set(expected)-reachable))
        write_json(out/'dependencies.json', {k: sorted(v) for k,v in graph.items()})

        done = set(core_sources)
        for name in order:
            if name == CLIENT:
                continue
            local = staged(name)
            if graph[local] - done:
                raise ValueError('Build order precedes required sources: ' + name)
            run([*flags, *all_roots, local], local.replace('/', '-'))
            done.add(local)
        # Recompile the original twelve-report client separately while retaining the
        # exact previously validated object in the staged combined kernel closure.
        (work/'core-client-probe').mkdir()
        clone = work/'core-client-probe/HopfSpheresClient.v'
        shutil.copyfile(work/CORE_CLIENT, clone)
        original = run([*flags, *roots, '-Q','core-client-probe','Independent',
                        'core-client-probe/HopfSpheresClient.v'], 'fresh-four-client')
        reports = assumption_reports(clone, original)
        if [r['command'] for r in reports] != ['Print Assumptions ' + n + '.' for n in CORE_REPORTS]:
            raise ValueError('Core twelve type/assumption probes changed')
        if reports != prior['endpoint_assumptions'][CORE_CLIENT]:
            raise ValueError('Core individual assumption sets differ from their accepted receipt')
        if {v for r in reports for v in r['axioms']} != CORE_AXIOMS:
            raise ValueError('Core axiom set differs from the eight licensed HoTT principles')
        client_log = run([*flags, *all_roots, CLIENT], 'fresh-optional-client')
        extra_reports = assumption_reports(work/CLIENT, client_log)
        targets = re.findall(r'^\s*Print Assumptions\s+([\w.]+)\s*\.\s*$', (work/CLIENT).read_text(), re.M)
        if not targets or [r['command'] for r in extra_reports] != ['Print Assumptions ' + n + '.' for n in targets]:
            raise ValueError('Missing or unexpected optional assumption reports')
        observed = {v for r in extra_reports for v in r['axioms']}
        print('Optional assumption names:', ', '.join(sorted(observed)), flush=True)
        if observed - OPTIONAL_AXIOMS:
            raise ValueError('Undocumented optional assumptions: ' + str(observed - OPTIONAL_AXIOMS))
        meta['core_assumption_reports'] = reports
        meta['optional_assumption_reports'] = extra_reports
        meta['optional_assumption_names_as_printed'] = sorted(observed)
        kernel = run(['check', '-indices-matter', '-o', *all_roots,
                      'Independent.SupplementClient', 'Independent.HopfSpheresClient'], 'recursive-kernel')
        if 'Modules were successfully checked' not in kernel:
            raise ValueError('Recursive kernel completion is missing')
        closure = {}
        for item in re.findall(r'\bintern ([^\s]+\.vo)\s',kernel):
            obj = (work/item).resolve()
            name = obj.with_suffix('.v').relative_to(work).as_posix()
            if name not in expected:
                raise ValueError('Unexpected checked object: ' + name)
            verify(obj.with_suffix('.v'), expected[name])
            if name in prior_objects:
                verify(obj, prior_objects[name])
            closure[name] = digest(obj)
        if set(closure) != set(expected):
            raise ValueError('Kernel closure omits ' + str(set(expected)-set(closure)))
        write_json(out/'kernel-closure.json', closure)
        write_json(out/'all-proof-sources.json', expected)
        meta.update(status='passed', checked_gallina_modules=len(closure),
                    base_modules=len(core_sources), additional_modules=len(added),
                    kernel_closure_sha256=digest(out/'kernel-closure.json'))
    except BaseException as error:
        meta.update(status='failed', error=str(error))
        raise
    finally:
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        meta.update(seconds=time.monotonic()-start, children_user_seconds=usage.ru_utime,
                    children_system_seconds=usage.ru_stime)
        write_json(out/'receipt.json', meta)
    print('PASSED', out/'receipt.json', flush=True)


if __name__ == '__main__':
    main()
