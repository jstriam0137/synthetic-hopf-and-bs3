"""Compile independent parts of an Agda import graph in a fresh source tree."""
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import time


def graph_edges(dot):
    nodes = dict(re.findall(r'(m\d+)\s*\[label="([^"]+)"\]', dot))
    dependencies = {m: set() for m in nodes.values()}
    for src, dst in re.findall(r'(m\d+)\s*->\s*(m\d+)', dot):
        dependencies[nodes[src]].add(nodes[dst])
    return dependencies


def partition(dot, inventory, anchors, external):
    dependencies = graph_edges(dot)
    if set(dependencies) != set(inventory):
        raise ValueError("The build graph and audited module inventory differ")
    checked = {m for m in dependencies if inventory[m]["layer"] != "compiler"}
    if not external <= checked:
        raise ValueError("An external client is absent from the checked source graph")
    # External source modules are compiled afterwards in a physically separate tree.
    public = checked - external
    signatures = {m: set() for m in public}
    for anchor in sorted(set(anchors) & public):
        todo, seen = [anchor], set()
        while todo:
            node = todo.pop()
            if node in public and node not in seen:
                seen.add(node)
                signatures[node].add(anchor)
                todo.extend(dependencies[node])
    classes = defaultdict(set)
    for node, sig in signatures.items():
        classes[tuple(sorted(sig))].add(node)
    groups = sorted(classes.values(), key=lambda g: sorted(g))
    owner = {m: idx for idx, g in enumerate(groups) for m in g}
    batches = []
    for idx, group in enumerate(groups):
        local_dependencies = set()
        incoming = set()
        for mod in group:
            for dep in dependencies[mod]:
                if dep in external:
                    raise ValueError(f"Public module {mod} imports external client {dep}")
                if dep in group:
                    local_dependencies.add(dep)
                elif dep in owner:
                    incoming.add(owner[dep])
        batches.append((sorted(incoming), sorted(group - local_dependencies), sorted(group)))
    return batches


def precompile(run, root, profile, common, rts, sample, audit):
    import json
    inventory = json.loads((root / "evidence/inventory.json").read_text())["modules"]
    manifest = json.loads((root / "manifest.json").read_text())
    external = {p.removeprefix("client/").removesuffix(".agda").replace("/", ".")
                for p in manifest["build"]["clients"]}
    batches = partition((root / "evidence/compiler-graph.dot").read_text(), inventory,
                        profile["anchors"], external)
    folder = run / "private-build-modules"
    folder.mkdir()
    jobs = {}
    for idx, (requires, roots, members) in enumerate(batches):
        name = f"BuildBatch{idx:03d}"
        source = folder / (name + ".agda")
        source.write_text("{-# OPTIONS --safe --cubical #-}\nmodule " + name + " where\n"
                          + "".join("import " + mod + "\n" for mod in roots))
        jobs[idx] = (requires, members, name, source)
    workers = profile["workers"]
    audit["concurrency"] = workers
    audit["private_batches"] = []
    # Reservations include a margin over the measured compiler heap and native memory.
    # Each batch still starts a fresh compiler and uses the original proof-checking flags.
    reservations = profile["estimated_batch_memory_mib"]
    budget = profile["memory_budget_mib"]
    memory = {idx: reservations[name] for idx, (_, _, name, _) in jobs.items()}
    if any(amount <= 128 or amount > budget for amount in memory.values()):
        raise ValueError("Invalid compiler memory reservation")
    audit["scheduler_memory_budget_mib"] = budget
    successors = defaultdict(set)
    for idx, (requires, _, _, _) in jobs.items():
        for dep in requires:
            successors[dep].add(idx)
    estimates = profile.get("estimated_module_seconds", {})
    @lru_cache(None)
    def longest_remaining(idx):
        own = sum(estimates.get(m, 1.0) for m in jobs[idx][1])
        return own + max((longest_remaining(d) for d in successors[idx]), default=0)
    start = time.monotonic()
    def compile_batch(idx):
        _, members, name, source = jobs[idx]
        cmd = common + ["-i", str(folder), str(source)] + rts
        t = time.monotonic()
        with (run / (name + ".log")).open("w") as log:
            result = subprocess.run(cmd, cwd=run, stdout=log, stderr=subprocess.STDOUT)
        end = time.monotonic()
        return dict(batch=name, modules=members, reserved_mib=memory[idx], argv=cmd, code=result.returncode, seconds=end-t,
                    start_seconds=t-start, end_seconds=end-start)
    pending, complete, active = set(jobs), set(), {}
    error = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or active:
            ready = sorted((i for i in pending if set(jobs[i][0]) <= complete),
                           key=lambda i: (-longest_remaining(i), i))
            used = sum(memory[i] for i in active.values())
            for idx in ready if not error else ():
                if len(active) >= workers:
                    break
                if used + memory[idx] > budget:
                    continue
                used += memory[idx]
                pending.remove(idx)
                active[pool.submit(compile_batch, idx)] = idx
            if not active:
                if pending and not error:
                    raise ValueError("No ready build batch in the recorded dependency graph")
                break
            sample()
            finished, _ = wait(active, timeout=0.20, return_when=FIRST_COMPLETED)
            for task in finished:
                idx = active.pop(task)
                rec = task.result()
                audit["private_batches"].append(rec)
                if rec["code"]:
                    error = error or rec["code"]
                else:
                    complete.add(idx)
    return error
