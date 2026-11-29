"""Use the original batch measurements to choose additional parallel scheduling anchors."""
import argparse
from collections import defaultdict
from functools import lru_cache
import heapq
import importlib.util
import json
from pathlib import Path


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("package",type=Path)
    cli.add_argument("evidence",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("--component-costs",type=Path,
                     help="Use source-checked component wall seconds only as scheduler estimates.")
    args=cli.parse_args()
    package,evidence=args.package,args.evidence
    spec=importlib.util.spec_from_file_location("agda_parallel",package/"agda_parallel.py")
    algorithm=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(algorithm)
    receipt=json.loads((evidence/"receipt.json").read_text())
    manifest=json.loads((package/"manifest.json").read_text())
    inventory=json.loads((package/"evidence/inventory.json").read_text())["modules"]
    graph=(package/"evidence/compiler-graph.dot").read_text()
    profile=manifest["build"]["parallel"]
    workers=profile["workers"]
    external={p.removeprefix("client/").removesuffix(".agda").replace("/",".") for p in manifest["build"]["clients"]}
    costs={}
    for batch in receipt["private_batches"]:
        completed=[]
        for mod in batch["modules"]:
            record=inventory[mod]
            agda=evidence/Path(record["source"])
            direct=agda.with_suffix(".agdai")
            if direct.exists():
                completed.append((direct.stat().st_mtime,mod))
        if len(completed)!=len(batch["modules"]):
            # Cubical dependency interfaces are cached under the pinned .agda-lib
            # version. Their batches are short and not optimization candidates.
            for mod in batch["modules"]:
                costs[mod]=batch["seconds"]/len(batch["modules"])
            continue
        completed.sort()
        start=completed[-1][0]-batch["seconds"]
        for end,mod in completed:
            costs[mod]=max(0.05,end-start)
            start=end
    overrides={}
    if args.component_costs:
        overrides=json.loads(args.component_costs.read_text())
        for mod,seconds in overrides.items():
            if mod not in costs or not 0<seconds<7200:
                raise ValueError("Invalid estimated cost for "+mod)
            costs[mod]=seconds
    def simulate(anchors):
        batches=algorithm.partition(graph,inventory,anchors,external)
        succ=defaultdict(list)
        for i,(req,_,_) in enumerate(batches):
            for upstream in req:
                succ[upstream].append(i)
        # Pay a modest additional interface-load estimate per compiler process.
        weights={i:sum(costs[m] for m in g)+1.5 for i,(_,_,g) in enumerate(batches)}
        @lru_cache(None)
        def remain(i):
            return weights[i]+max((remain(j) for j in succ[i]),default=0)
        wait=set(range(len(batches)))
        finished=set()
        active=[]
        clock=0
        while wait or active:
            ready=sorted((i for i in wait if set(batches[i][0])<=finished),key=lambda i:(-remain(i),i))
            for i in ready[:workers-len(active)]:
                wait.remove(i)
                heapq.heappush(active,(clock+weights[i],i))
            clock,i=heapq.heappop(active)
            finished.add(i)
        return clock,len(batches)
    chosen=list(profile["anchors"])
    origin=simulate(chosen)
    additions=[]
    candidates={m for m,t in costs.items() if t>22 and m.startswith("Hopf.") and m not in chosen}
    while candidates:
        current=simulate(chosen)
        trial=min((simulate(chosen+[m])[0],m) for m in candidates)
        if trial[0]>=current[0]-5:
            break
        _,mod=trial
        additions.append(mod)
        chosen.append(mod)
        candidates.remove(mod)
    result=dict(original_prediction=origin,selected_prediction=simulate(chosen),added_anchors=additions,
                adjusted_component_estimates=overrides,module_seconds={m:round(t,3) for m,t in sorted(costs.items())},
                notes="Interface completion intervals within each original batch are an estimate; only a new full build gives a measured outcome.")
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(origin,simulate(chosen),additions)


if __name__=="__main__":
    main()
