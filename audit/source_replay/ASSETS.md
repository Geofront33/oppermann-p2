# Proof replay inputs

`python3 replay-source.py` downloads these assets from the repository's [proof replay downloads](https://github.com/Geofront33/oppermann-p2/releases/tag/lean-unified-replay). You can also provide a local copy of the assets with `--assets-dir PATH`. The dependency source revisions are pinned separately in [`lake-manifest.json`](../../oppermann-p2/lake-manifest.json).

| Asset | Contents | SHA-256 records |
| --- | --- | --- |
| `oppermann-shared-inputs.tar.zst` | Shared certificate inputs | [Archive](../../oppermann-shared-inputs.tar.zst.sha256), [members](shared-inputs.sha256) |
| `oppermann-spaced-source.tar.zst` | Generated Lean modules for the finite sieve | [Archive](../../oppermann-p2/spaced-archives.sha256), [members](../../oppermann-p2/spaced-assets.sha256) |
| `oppermann-spaced-runtime.tar.zst` | Binary and text inputs read by the finite-sieve modules | [Archive](../../oppermann-p2/spaced-archives.sha256), [members](../../oppermann-p2/spaced-assets.sha256) |
| `oppermann-extra-inputs.tar` | 45 initial prime-window certificates, two Legendre dyadic tables, and eight wheel-sieve data files | [Members](../../SHA256SUMS) |

To prepare `oppermann-extra-inputs.tar`, use a source directory containing the 55 certificate files at the paths recorded in `SHA256SUMS`.

```sh
python3 replay-source.py --pack-extra-inputs /path/to/certificate-source /path/to/assets/oppermann-extra-inputs.tar
```

The packer and the source replay independently verify the 55 member hashes. The [release archive checksums](release-assets.sha256) identify the four distributed files. The default build uses four workers and at most two simultaneous proof modules. It reserves an isolated slot for three memory-intensive modules and uses a 24,576 MiB Lean cap for the two that required it in the source replay. Other modules have a default 15,500 MiB cap.
