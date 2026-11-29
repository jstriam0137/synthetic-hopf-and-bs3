"""Summarize two independently completed source-only core builds on their original scopes."""
import argparse,hashlib,json
from pathlib import Path
cli=argparse.ArgumentParser()
cli.add_argument('run',type=Path)
args=cli.parse_args()
here=Path(__file__).resolve().parent
run=args.run.resolve()
state=json.loads((run/'state.json').read_text())
source=Path(state['core_source'])
new=Path(state['core_dir'])
old=Path(json.loads((here/'baseline.json').read_text())['validated_tree'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def facts(tree):
    logs=tree/'logs'
    r=json.loads((logs/'receipt.json').read_text())
    if r['status']!='passed' or r['acceptance']!='passed':raise ValueError('Unaccepted core')
    closure=json.loads((logs/'kernel-closure.json').read_text())
    for n,h in closure.items():
        if sha((tree/n).with_suffix('.vo'))!=h:raise ValueError(n)
    ranges={k:len([n for n in closure if n.startswith(k+'/')]) for k in ('hott','project','client')}
    sizes={k:sum((tree/n).with_suffix('.vo').stat().st_size for n in closure if n.startswith(k+'/')) for k in ranges}
    audit=json.loads((logs/'source-audit.json').read_text())
    return {'wall_seconds':r['seconds'],'kernel_seconds':r['commands']['recursive kernel validation']['seconds'],
       'cpu_user_seconds':r['children_user_seconds'],'cpu_kernel_seconds':r['children_system_seconds'],
       'peak_sum_rss_kib':r['sampled_aggregate']['rss_kib'],'peak_sum_swap_kib':r['sampled_aggregate']['swap_kib'],
       'swap_activity':{k:r['swap_counters_final'][k]-r['swap_counters_initial'][k] for k in r['swap_counters_initial']},
       'objects':ranges,'object_bytes':sizes,'reports':r['endpoint_assumptions'],
       'context_axioms':sorted(audit['recursive_context_axioms']),'files':r['compiler_files'],'versions':r['version'],
       'source_manifest_sha256':r['manifest_sha256'],'closure_sha256':sha(logs/'kernel-closure.json'),
       'source_audit_sha256':sha(logs/'source-audit.json'),'receipt_sha256':sha(logs/'receipt.json'),
       'jobs':r['jobs'],'client_source_sha256':sha(tree/'client/HopfSpheresClient.v'),
       'client_log_sha256':sha(logs/'external-HopfSpheresClient.log'),'kernel_log_sha256':sha(logs/'kernel.log')}
a,b=facts(old),facts(new)
if b['source_manifest_sha256']!=sha(source/'proofs.json'):raise ValueError('Source manifest differs')
out={'original':a,'optimized':b,'same_endpoint_assumptions':a['reports']==b['reports'],
     'same_client_source':a['client_source_sha256']==b['client_source_sha256'],
     'same_compiler_files':a['files']==b['files'],'same_kernel_context':a['context_axioms']==b['context_axioms'],
     'percent_reduction':{k:100*(a[k]-b[k])/a[k] for k in ('wall_seconds','kernel_seconds','peak_sum_rss_kib','cpu_user_seconds','cpu_kernel_seconds')}}
(run/'core-comparison.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
for k in ('wall_seconds','kernel_seconds','peak_sum_rss_kib'):
    print(k,a[k],b[k],out['percent_reduction'][k])
print('assumptions identical',out['same_endpoint_assumptions'],'object bytes',a['object_bytes'],b['object_bytes'])
