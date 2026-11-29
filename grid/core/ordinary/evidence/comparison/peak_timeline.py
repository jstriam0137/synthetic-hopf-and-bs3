"""Locate a measured maximum in the concurrent compiler timeline."""
from pathlib import Path
import argparse,csv,json
cli=argparse.ArgumentParser()
cli.add_argument('logs',type=Path)
args=cli.parse_args()
data=json.loads((args.logs/'receipt.json').read_text())
with (args.logs/'resources.csv').open() as f:
    profile=list(csv.DictReader(f))
offset=float(profile[0]['monotonic_seconds'])
peak=max(profile,key=lambda r:int(r['aggregate_rss_kib']))
t=float(peak['monotonic_seconds'])-offset
working=[(n,round(v['start'],3),round(v['seconds'],3)) for n,v in data['commands'].items()
    if 'start' in v and v['start']<=t<=v['start']+v['seconds']]
print(json.dumps({'rss_kib':int(peak['aggregate_rss_kib']),'seconds_after_first_sample':t,'active':working},indent=2))
