"""Install the measured batch ordering and RAM budget in a new source-only candidate."""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def fit(root, profile, proofs):
    manifest=json.loads((root/"manifest.json").read_text())
    inventory=json.loads((root/"evidence/inventory.json").read_text())
    plan=json.loads(profile.read_text())
    sys.path.insert(0,str(root))
    from agda_parallel import partition
    public=manifest["build"]
    external={f.removeprefix("client/").removesuffix(".agda").replace("/",".") for f in public["clients"]}
    groups=partition((root/"evidence/compiler-graph.dot").read_text(),inventory["modules"],plan["anchors"],external)
    if [g[2] for g in groups]!=plan["partition"]:
        raise ValueError("The measured batch reservations belong to a different partition")
    knobs=("workers","anchors","estimated_module_seconds","estimated_batch_memory_mib","memory_budget_mib")
    public["parallel"].update({k:plan[k] for k in knobs})
    sched=root/"agda_parallel.py"
    text=sched.read_text()
    edits=[('    audit["private_batches"] = []','''    audit["private_batches"] = []
    # Reservations include a margin over the measured compiler heap and native memory.
    # Each batch still starts a fresh compiler and uses the original proof-checking flags.
    reservations = profile["estimated_batch_memory_mib"]
    budget = profile["memory_budget_mib"]
    memory = {idx: reservations[name] for idx, (_, _, name, _) in jobs.items()}
    if any(amount <= 128 or amount > budget for amount in memory.values()):
        raise ValueError("Invalid compiler memory reservation")
    audit["scheduler_memory_budget_mib"] = budget'''),
           ('        return dict(batch=name, modules=members, argv=cmd, code=result.returncode, seconds=end-t,',
            '        return dict(batch=name, modules=members, reserved_mib=memory[idx], argv=cmd, code=result.returncode, seconds=end-t,'),
           ('            for idx in ready[:workers-len(active)] if not error else ():\n                pending.remove(idx)',
            '''            used = sum(memory[i] for i in active.values())
            for idx in ready if not error else ():
                if len(active) >= workers:
                    break
                if used + memory[idx] > budget:
                    continue
                used += memory[idx]
                pending.remove(idx)''')]
    for old,new in edits:
        if text.count(old)!=1:raise ValueError(old)
        text=text.replace(old,new)
    sched.write_text(text)
    for n in proofs:
        entry=inventory["modules"][n]
        if entry["layer"]!="project":raise ValueError(n)
        f=entry["source"]
        entry["sha256"]=manifest["files"][f]=sha(root/f)
    inv=root/"evidence/inventory.json"
    inv.write_text(json.dumps(inventory,ensure_ascii=False,indent=2)+"\n")
    manifest["files"]["evidence/inventory.json"]=sha(inv)
    manifest["files"]["agda_parallel.py"]=sha(sched)
    (root/"manifest.json").write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n")
    print(sha(root/"manifest.json"),len(groups),public["parallel"]["workers"])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("profile",type=Path)
    p.add_argument("--changed-proof",action="append",default=[])
    a=p.parse_args()
    fit(a.root,a.profile,a.changed_proof)
