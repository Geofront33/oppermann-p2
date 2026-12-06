# Frozen dependencies

| Component | Revision and files used |
| --- | --- |
| Lean | `leanprover/lean4:v4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`. Its Lake dependency revisions are in the bundled lockfile. |
| Compact ordinary RH formalization | [lsernau/grh-lean](https://github.com/lsernau/grh-lean), `72fead102f663d5c7a407964a13dc0cf9d977207`. The 794 source modules used by the proof are vendored. |
| Schoenfeld's estimates | [AndrewVSutherland/schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean), `0e52d7b1a83fb548f6395546828a923a2e3d9627`. The 79 selected source modules are vendored, including modules from its pinned PrimeNumberTheoremAnd dependency. |
| Legendre sieve support | [Geofront33/legendre-p2](https://github.com/Geofront33/legendre-p2), `9de9031085733f7060e4102fda4c7d198b4df8f8`. The original archive contains 696 identical modules from that revision and 24 additional modules from the audited Oppermann build. It also supplies two modules from the pinned revision reached by source imports. |

The original archive contains 3,570 generated Lean modules and their binary or
text inputs. Its transport map
[`generated-source-relocation.json`](generated-source-relocation.json)
gives old and portable source hashes for files whose input or output
locations were made relative to the proof directory. The Lean proofs,
data encodings and arithmetic checks use the same declarations.

The current [source plan](module-plan.json) selects the modules reachable
from the current theorem. Retained inputs are in the shared replay
archive. Its `shared-input-origins.tsv` identifies each input's original
original path and SHA-256, including the retained terminal inputs placed at the
paths used by Lean. The [finite-sieve plan](oppermann-p2/spaced-module-plan.json)
lists the new generated sources and inputs. The driver derives logical
module names from these paths and prepares the required output
directories.

The earlier [Oppermann formalization guide](oppermann-p2/FORMALIZATION.md)
records the discovery and generation of the certificates. The release
driver uses the fixed source files and inputs supplied here.
