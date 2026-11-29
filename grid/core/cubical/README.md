# Synthetic Hopf fibrations in Cubical Agda

The library constructs the real, complex, quaternionic and octonionic Hopf fibrations from one finite multiplication factory, including the H-space on the library’s 7-sphere. The five independent clients check the four rows and their common interface.

With the pinned Agda compiler installed, change into `agda/` and run `AGDA=/path/to/pinned/agda python3 build.py`. The driver builds from source in a fresh directory.

The clean laptop build took **2,007.681 seconds**. [Changes and build instructions](OPTIMIZATION.md) · [Endpoint producers](agda/AGDA-PRODUCERS.md) · [Source and timing comparison](optimization-evidence/optimization-audit.json) · [Full laptop receipt](optimization-evidence/receipt.json)
