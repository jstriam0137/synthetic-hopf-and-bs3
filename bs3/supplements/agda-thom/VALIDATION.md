# Laptop validation of the four supplemental modules

| Build | Initial interfaces | Modules in terminal graphs | Seconds | Peak sampled aggregate RSS, KiB | Sampled process swap, KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| clean | 0 | 1003 | 631.617 | 2,737,564 | 508 |
| warm | 985 | 1003 | 38.215 | 2,081,952 | 0 |

The clean run compiled the project and Cubical dependencies from source. The incremental run copied interfaces from an earlier checkout. The timer includes all compiler steps and the final source/audit checks, on the installed pinned runtime. Both runs used one Agda compiler at a time on a laptop also doing Rocq work.

The source hashes, full commands, CPU times, graphs, logs and foundations inventory are under [clean evidence](evidence/clean/receipt.json) and [warm evidence](evidence/warm/receipt.json). These receipts cover the four supplements and their prerequisites. The original four-row Hopf endpoints and full three-doubling BS³ library have separate receipts.
