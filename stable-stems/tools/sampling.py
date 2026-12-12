"""Run the checkpoint's public clean client harness and sample its entire process tree on Linux."""
import argparse
import json
import os
import platform
import subprocess
import time
from pathlib import Path


def memory():
    return {k: int(v.split()[0]) for k, v in
            (line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())}


def resources(pid):
    seen = set()
    todo = [pid]
    rss = swap = 0
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        try:
            path = Path("/proc", str(p))
            for thread in (path / "task").iterdir():
                todo.extend(map(int, (thread / "children").read_text().split()))
            for line in (path / "status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    rss += int(line.split()[1])
                elif line.startswith("VmSwap:"):
                    swap += int(line.split()[1])
        except (FileNotFoundError, ProcessLookupError):
            continue
    return rss, swap


def save(path, values):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(values, indent=2) + "\n")
    temporary.replace(path)


