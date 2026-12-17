# Verification record

## Sources

The local import closure of `Eac3` comprises 210 modules (20,742 lines), including the root, 207 files in `Eac3/` and two in `ThirdParty/OAI/`. It imports 320 EAC21 modules transitively. The separate `Axioms.lean` adds 34 lines.

The SHA-256 digest of the sorted source checksums is `9afa5c1b0696e0416cc5d498feca6e1ca758e6586c742612e9ff3d54638e4aaf`. Run this in a clean checkout at the repository root with GNU tools. It hashes the sorted list of per-file checksums, including paths. It covers Lean sources, the Lake configuration and manifest, and the toolchain, excluding `.lake`. Documentation and the proof export are outside this digest.

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

The check used Lean 4.36.0, mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and EAC21 at `f427906ba88a5a2e535999bd12ed0492c3d7d4d3`. In a clean copy, `lake exe cache get` fetched all ten pinned packages and decompressed 9,117 cache files. We compiled EAC21 offline. The pins were unchanged, so we reused the built EAC21 and mathlib dependencies in a fresh copy with no local build artefacts.

We rebuilt all 210 local modules from the final files, ran `Axioms.lean` and the controls, then ran kernel replay and nanoda on one export containing both final theorems. Compilation and checking ran offline on one core per command with the home directory hidden. The source digest was the same before and after every stage.

The three local stages in the [README](README.md#build) took 137.5, 207.0 and 169.6 seconds, excluding the dependency builds. The default build finished on its second invocation (122.7 seconds for that invocation). Lake reported 19,311 jobs including reused jobs and no local compiler warnings.

## Axioms

`lake env lean Axioms.lean` checked the two types in the README and printed the 22 dependency reports below in 3.3 seconds.

```text
'Eac3.lemmaR2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.propR' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.dense_exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.Curve.constant_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.mantovaMasser_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.mantovaMasser' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.Curve.infinite_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.e2Full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.quotientSurface3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.case_h1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.rank_one_top_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.case_h2_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.rationalSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.Leg.complex_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.realTransverseSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.nonInertFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.Inert.sumZeroDependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.Inert.sumZeroIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.theoremT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.eac_dim3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.eac_three_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Eac3.eac_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In a separate control file used at verification, replacing either proof by `sorry` added `sorryAx` to its dependencies. Deriving `False` from `bogus_control : False` reported only `bogus_control`.

A separate check resolved all 123 declarations in the full README index (112 local, 11 EAC21), including all 39 in Appendix A, and matched them to their defining files. The control and index checks were run separately from the commands supplied here. Their test files are outside the repository.

## Kernel replay

We exported `Eac3.eac_three_infinite`, `Eac3.eac_three` and their dependencies once. Decoding the names confirmed both theorem records and exactly three axioms, `propext`, `Classical.choice` and `Quot.sound`. Both checkers accepted the same 786,683,982-byte export. Its SHA-256 was `7d68cd2c204f4252b79548e4f06c148a617e679d34a43ceb14ca7fbd17361dd9` before and after both runs.

| Command | Elapsed seconds |
|---|---:|
| `leanexport` | 34.2 |
| `leanchecker-paranoid` | 225.8 |
| `nanoda_bin` | 127.3 |

After `lake build`, run these commands at the repository root with Bash, Python 3 and GNU `sha256sum` available. They overwrite `eac_three.ndjson`, `eac_three.ndjson.sha256` and `nanoda.json`. Lean 4.36.0 supplies both checkers. The first replays the export in an empty kernel. The second checks it independently with the three-axiom allowlist. Require successful exits from both. The checksum tests detect changes during checking. Compare the initial digest with the value above separately.

```bash
set -eo pipefail
lake env leanexport Eac3.Main -- Eac3.eac_three_infinite Eac3.eac_three > eac_three.ndjson
sha256sum eac_three.ndjson | tee eac_three.ndjson.sha256
lake env leanchecker-paranoid --from-export eac_three.ndjson
sha256sum -c eac_three.ndjson.sha256
python3 - <<'PY'
import json
from pathlib import Path
Path("nanoda.json").write_text(json.dumps({
    "use_stdin": False,
    "export_file_path": str(Path("eac_three.ndjson").resolve()),
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 1,
    "nat_extension": True,
    "string_extension": True
}))
PY
lake env nanoda_bin nanoda.json
sha256sum -c eac_three.ndjson.sha256
```

## Source scan

The 211 local Lean files contain no `sorry`, `admit`, `axiom` declaration, `opaque`, `unsafe`, `implemented_by`, `@[extern]`, `native_decide`, `Lean.ofReduceBool` or `debug.skipKernelTC`. They contain no `#check` or `#eval`. All `#print` commands are in `Axioms.lean`. The only options set in Lean source are `maxHeartbeats` and `synthInstance.maxHeartbeats`.

Lake fetches EAC21 separately. Across the 220 files here and the 337 in EAC21, the only byte-identical file was `lean-toolchain`. We also compared source texts after collapsing whitespace and dropping blank lines. The 211 local and 329 EAC21 Lean files shared 345 distinct lines of standard syntax, imports and proof idioms. The longest match was four lines, twice applying `eventually_all.mpr` and introducing an index.
