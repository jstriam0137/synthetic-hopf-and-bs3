"""Time a source-only four-case Rocq build followed by the retained manuscript interfaces on one clock."""
import argparse,datetime,hashlib,importlib.util,json,os,resource,subprocess,sys,tempfile,threading,time
from pathlib import Path
sys.dont_write_bytecode=True
def sha(p):
    with p.open('rb') as f:
        h=hashlib.sha256()
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
        return h.hexdigest()
def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('core',type=Path);arg.add_argument('manuscript',type=Path)
    arg.add_argument('--work-parent',type=Path,required=True);arg.add_argument('--jobs',type=int,choices=range(1,9),default=6)
    a=arg.parse_args();core=a.core.resolve();addon=a.manuscript.resolve()
    out=Path(tempfile.mkdtemp(prefix='retained-hopf-',dir=a.work_parent.resolve()))
    print(out,flush=True)
    # The trusted runner is the one shipped beside the core's proof-source manifest.
    spec=importlib.util.spec_from_file_location('core_resource_measurement',core/'build.py')
    lib=importlib.util.module_from_spec(spec);spec.loader.exec_module(lib)
    if any(p.suffix in ('.vo','.vos','.vok','.vio') for src in (core,addon) for p in src.rglob('*')):raise ValueError('Proof object in distribution input')
    sources=json.loads((core/'proofs.json').read_text());options=json.loads((addon/'manifest.json').read_text())
    if options['requires_core_source_manifest_sha256']!=sha(core/'proofs.json'):raise ValueError('Manuscript/core pin mismatch')
    extra={n:h for n,h in options['files'].items() if n.endswith('.v')}
    start=time.monotonic();peak={'rss_kib':0,'swap_kib':0};stop=threading.Event()
    meta=dict(scope='All four core cases, all core public interfaces and the original manuscript extension; single clean laptop clock',
              start_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),limit_seconds=7200,
              jobs=a.jobs,commands=[],core_directory=str(core),manuscript_directory=str(addon),
              driver_sha256=sha(Path(__file__)),core_manifest_sha256=sha(core/'proofs.json'),addon_manifest_sha256=sha(addon/'manifest.json'),
              initial_swap_counters=lib.swap_state(),initial_meminfo=Path('/proc/meminfo').read_text())
    def run(label,command):
        cmd=[str(x) for x in command];t=time.monotonic()
        with (out/(label+'.log')).open('xb') as log:r=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
        meta['commands'].append(dict(label=label,argv=cmd,exit=r.returncode,start=t-start,seconds=time.monotonic()-t,log_sha256=sha(out/(label+'.log'))))
        if r.returncode:raise ValueError(label+' failed; see '+str(out/(label+'.log')))
    with (out/'aggregate-process-tree.csv').open('x') as sample:
        print('monotonic_seconds,processes,aggregate_rss_kib,aggregate_swap_kib',file=sample,flush=True)
        watch=threading.Thread(target=lib.monitor,args=(stop,peak,sample));watch.start()
        try:
            run('core',[sys.executable,'-u',core/'build.py','--jobs',str(a.jobs),'--work-parent',out])
            runs=list(out.glob('ordinary-hopf-*/logs/receipt.json'))
            if len(runs)!=1:raise ValueError('Expected one fresh core receipt')
            indexed=runs[0];native=indexed.parent.parent;first=json.loads(indexed.read_text())
            if (first['acceptance'],first['proof_validation'],first['manifest_sha256'])!=('passed','passed',meta['core_manifest_sha256']):raise ValueError('Core validation failed')
            meta.update(core_seconds=first['seconds'],core_receipt=str(indexed.relative_to(out)),core_receipt_sha256=sha(indexed))
            run('manuscript',[sys.executable,'-u',addon/'build.py',native,'--output',out/'manuscript'])
            report=out/'manuscript/receipt.json';second=json.loads(report.read_text())
            if second['status']!='passed' or second['core_receipt_sha256']!=sha(indexed) or second['addon_manifest_sha256']!=meta['addon_manifest_sha256']:raise ValueError('Supplement binding failed')
            if (second['base_modules'],second['additional_modules'],second['checked_gallina_modules'])!=(len(sources),len(extra),len(sources)+len(extra)):raise ValueError('Combined closure mismatch')
            meta.update(proof_validation='passed',manuscript_seconds=second['seconds'],manuscript_receipt_sha256=sha(report),modules=second['checked_gallina_modules'])
        except Exception as exc:
            meta.update(proof_validation='failed',error=str(exc));raise
        finally:
            stop.set();watch.join()
            usage=resource.getrusage(resource.RUSAGE_CHILDREN);seconds=time.monotonic()-start
            meta.update(seconds=seconds,sampled_aggregate=peak,sample_period_seconds=.2,swap_counters_final=lib.swap_state(),
                        user_cpu_seconds=usage.ru_utime,system_cpu_seconds=usage.ru_stime,
                        acceptance='passed' if seconds<7200 and meta.get('proof_validation')=='passed' else 'failed')
            (out/'retained-receipt.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(meta['acceptance'],meta['seconds'],out/'retained-receipt.json',flush=True)
    if meta['acceptance']!='passed':raise SystemExit(2)
if __name__=='__main__':main()

