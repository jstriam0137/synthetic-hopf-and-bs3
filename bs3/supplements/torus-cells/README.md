# Maximal torus of BS³ and quaternionic projective cell quotients

The [external client](clients/TorusAndCells.v) exports a pointed map from K(ℤ,2) to the published BS³, a pointed equivalence from its homotopy fibre to S² and a formula for the marked fibre inclusion. It also computes the pointed cofiber of each inclusion HPⁿ → HPⁿ⁺¹ as S⁴⁽ⁿ⁺¹⁾, the basepoint fibre of the stage classifier as S³⁺⁴ⁿ, its connectivity and the induced equivalence of truncations. All seven declarations refer to the same delooping.

The client adapts its published loop coordinate with the pointed sphere equivalence `SphereUniverses.SphereUniverses.in_base_universe`. This transports the equivalence to the universe required by the projective cell theorem. The four original proof files and their archive member names are pinned in the [source manifest](manifest.json). [Torus theorem](original/MaximalTorusOfBS3.v) · [Cell-quotient theorem](original/QuaternionicCellQuotient.v)

## Reproduce the build

Use Linux or WSL, Python 3.11+, the stock BS³ release's pinned Rocq 9.0.1 / OCaml 4.14.2 opam switch, and a new job directory on a native Linux filesystem. In the published repository the runner locates the frozen core input under `bs3/rocq/`. From this supplementary directory, run

```sh
python3 run.py "$HOME/hopf-torus-replay"
```

For the standalone release asset, extract it and also download `bs3-ordinary-rocq-9.0.1-20261129-verified.zip`. Pass the path to that companion archive with `--core-archive /path/to/bs3-ordinary-rocq-9.0.1-20261129-verified.zip`. The runner accepts its inner `bs3-rocq-source.zip` directly as well. The opam switch defaults to the active switch. Select a specific installed switch with `--switch NAME`. Append `--preflight` to check the pinned inputs and toolchain alone.

The runner stages the exact frozen core and builds it in `replay/`, then runs the measured supplement verifier in `supplement/`. To reuse a validated core job with its frozen `package/` and `replay/` directories beside one another, invoke `python3 check.py --job "$CORE_JOB" --core-zip "$CORE_ZIP" --result "$NEW_OUTPUT" --rocq "$ROCQ"`. For this lower-level command, `CORE_ZIP` is the inner `bs3-rocq-source.zip`. 

## Verification

The downstream laptop run compiled the four manuscript modules and the exported client from source against the validated core. Rocq compiled with SProp disabled and its stock recursive checker checked all 821 objects in the dependency closure with VM conversion disabled. The run took 1,722.783 seconds, including 1,667.313 seconds for the recursive check. Peak sampled aggregate process RSS was 3,469,776 KiB, with zero sampled process swap. The measurement begins with 816 imported core objects. The core has its own separate clean-build receipt.

The [receipt](receipt.json) identifies the actual compiler, source package, closure and steps. The [endpoint assumption reports](endpoint-assumptions.json) list dependencies for each of the seven declarations. The [kernel context](kernel-context.txt) lists declarations occurring across the entire checked closure. The downloadable asset contains the full kernel and compiler logs, resource samples, source audit, and source/object manifest under `evidence/`. The original logs retain the benchmark machine’s build paths. MIT covers the project contributions. The companion core supplies Coq-HoTT with its own licenses and notices.
