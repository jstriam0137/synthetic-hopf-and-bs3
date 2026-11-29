"""Fit an import schedule to one frozen laptop receipt, independently of proof code."""
import argparse
import heapq
import json
from functools import lru_cache
from pathlib import Path
import sys
import tarfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/"uniform-hopf-library/agda"))
from agda_parallel import partition


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cost-overrides",type=Path,help="Optional measured component estimates, in laptop-equivalent seconds")
    cli.add_argument("--output",type=Path,required=True)
    a=cli.parse_args()
    stats=json.loads((here/"development/memory-schedule.json").read_text())
    costs=json.loads((here/"development/structural-module-timing.json").read_text())["costs"]
    receipt=json.loads((here/"runs/structural-20261121T113245Z/receipt.json").read_text())
    with tarfile.open(here/"sources/cubical-structural-fe25245c.tar.gz") as t:
        manifest=json.load(t.extractfile("agda/manifest.json"))
        inv=json.load(t.extractfile("agda/evidence/inventory.json"))["modules"]
        dot=t.extractfile("agda/evidence/compiler-graph.dot").read().decode()
    public=manifest["build"]
    clients={n.removeprefix("client/").removesuffix(".agda").replace("/",".") for n in public["clients"]}
    original=public["parallel"]["anchors"]
    memory={n:stats["estimated_reservation_mib"][g["batch"]] for g in receipt["private_batches"] for n in g["modules"]}
    if a.cost_overrides:
        costs.update(json.loads(a.cost_overrides.read_text()))
    workers=7
    cap=15072
    def model(anchors):
        groups=partition(dot,inv,anchors,clients)
        after={k:[] for k in range(len(groups))}
        remaining={}
        reserve={}
        children={n:len(req) for n,(req,_,_) in enumerate(groups)}
        for k,(deps,_,ns) in enumerate(groups):
            for d in deps:after[d].append(k)
            remaining[k]=sum(costs[n] for n in ns)
            reserve[k]=max(512,max(memory[n] for n in ns))
        @lru_cache(None)
        def priority(n):return remaining[n]+max((priority(d) for d in after[n]),default=0)
        ready={n for n,v in children.items() if not v}
        running=[]
        used,clock=0,0
        while ready or running:
            for n in sorted(ready,key=lambda n:(-priority(n),n)):
                if len(running)<workers and used+reserve[n]<=cap:
                    heapq.heappush(running,(clock+remaining[n],n))
                    used+=reserve[n]
                    ready.remove(n)
            if not running:raise ValueError("Batch exceeds budget")
            clock,n=heapq.heappop(running)
            used-=reserve[n]
            for k in after[n]:
                children[k]-=1
                if not children[k]:ready.add(k)
        # Newly split batches incur an additional process and interface load.
        return clock+1.8*max(0,len(groups)-len(receipt["private_batches"])),groups,remaining,reserve
    anchors=list(original)
    candidates={n for n,s in costs.items() if n.startswith("Hopf.") and s>15 and n not in anchors}
    base=model(anchors)[0]
    while candidates:
        old=model(anchors)[0]
        v,n=min((model(anchors+[n])[0],n) for n in candidates)
        if v>=old-1.9:break
        anchors.append(n);candidates.remove(n)
    predicted,groups,durations,reservations=model(anchors)
    out=dict(anchors=anchors,workers=workers,memory_budget_mib=cap,
             estimated_module_seconds={n:round(x,3) for n,x in costs.items()},
             estimated_batch_memory_mib={f"BuildBatch{k:03d}":v for k,v in reservations.items()},
             partition=[g[2] for g in groups],added_anchors=anchors[len(original):],
             model_original_batches_seconds=base,model_repartitioned_seconds=predicted,
             note="Development scheduling model. Actual elapsed time and process RAM require a source-only run.")
    a.output.write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
    print(len(groups),base,predicted,out["added_anchors"])


if __name__=="__main__":
    main()
