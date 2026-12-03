# Agda compiler and runtime

Use the official Linux executable from **Agda v2.9.0-rc3**, commit `401135ce6525694bb9094159cecba77ddf115b73`. Its version banner says `2.9.0`. The release asset and its one executable were independently downloaded and hashed when preparing this guide. [Upstream release](https://github.com/agda/agda/releases/tag/v2.9.0-rc3)

Run the following from a fresh directory with `curl`, `tar`, `xz` and `sha256sum` available.

```sh
asset=Agda-v2.9.0-rc3-linux.tar.xz
curl -fL -o "$asset" "https://github.com/agda/agda/releases/download/v2.9.0-rc3/$asset"
echo "bde55ce6855fec13404e6837655b7a98d5174ae82e31525e17fc641dac742cc2  $asset" | sha256sum -c -
export AGDA_RUNTIME="$PWD/agda-runtime"
mkdir -p "$AGDA_RUNTIME/data"
tar -xJf "$asset" -C "$AGDA_RUNTIME" agda
export AGDA="$AGDA_RUNTIME/agda"
echo "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49  $AGDA" | sha256sum -c -
export XDG_DATA_HOME="$AGDA_RUNTIME/data"
"$AGDA" --setup
"$AGDA" --version
"$AGDA" --print-agda-data-dir
```

The last command should print `$AGDA_RUNTIME/data/agda/2.9.0` with the absolute path expanded. Keep these settings in the shell that launches the build. The driver checks the compiler and builtin source hashes and copies the runtime sources to a fresh directory. The 387 Cubical sources used by this supplement match Cubical 0.9 at `c37782bb4e382dc41035e0970409a0c17b55e6ce`. [Cubical sources](https://github.com/agda/cubical/tree/c37782bb4e382dc41035e0970409a0c17b55e6ce) · [Build and client](README.md)
