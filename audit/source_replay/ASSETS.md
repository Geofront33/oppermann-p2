# Proof replay inputs

`python3 replay-source.py` downloads four certificate archives from the [current replay release](https://github.com/Geofront33/oppermann-p2/releases/tag/source-replay) and four retained archives from the [earlier replay release](https://github.com/Geofront33/oppermann-p2/releases/tag/lean-unified-replay). You can also provide all eight assets in one local directory with `--assets-dir PATH`. The dependency source revisions are pinned separately in [`lake-manifest.json`](../../oppermann-p2/lake-manifest.json).

The four current archives contain 3,990 binary certificate files. The [manifest](current-inputs.json) pins the SHA-256 of each archive and of each member. The replay verifies the members before placing them in `oppermann-p2/generated/current/` beside their readers.

| Asset | Contents |
| --- | --- |
| `oppermann-fixed-checkpoints.tar.zst` | Fixed sieve checkpoints and replay data |
| `oppermann-stopped-trace.tar.zst` | Stopped-sieve recurrence data |
| `oppermann-finite-fees.tar.zst` | Finite-sieve charge data |
| `oppermann-fixed-head.tar.zst` | Head-cost certificate data |

The retained archives supply the shared inputs and sources still used by the current proof.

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

The packer and the source replay independently verify the 55 member hashes. The [earlier release checksums](release-assets.sha256) identify the four retained files. The default build uses four workers and at most two simultaneous proof modules. It runs each large seed in isolation with a 20,000 MiB Lean cap and assigns an 18,000 MiB cap to the fixed-checkpoint modules. Other modules have a default 15,500 MiB cap.
