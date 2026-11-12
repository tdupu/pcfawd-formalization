# Local Palomar package validation

Date: 2026-11-12 (America/New_York). Project path:
`preimage-fields/lean`. The accompanying private manuscript working
copy `latex/preimage-fields.tex` has SHA-256
`51e8226ddb14855bc171dcf4528768f90cc41c15fc74c6290fbf97263234c5ad`.

| Check | Result |
| --- | --- |
| Lean and Lake | Lean 4.35.0, Lake 5.0.0, `leanprover/lean4:v4.35.0`; matches Mathlib's pinned toolchain. |
| `lake build PreimageFieldsChallenge` | Passed, 3128 jobs; three expected Challenge `sorry` placeholders. |
| `lake build PreimageFieldsSolution` | Passed, 4019 jobs; parent-library linter warnings only. |
| `#print axioms` for three selected Solution theorems | Each reports `[propext, Classical.choice, Quot.sound]`. |
| `lake comparator --config comparator.json` | Cannot start on macOS: `bwrap` requires Linux namespaces. |
| `lake comparator --config comparator.json --inadvisably-no-sandbox` | Passed locally: “Lean default kernel accepts the solution” and “Your solution is okay!” This run is explicitly unsandboxed and is not a Palomar verification receipt. |
| Challenge size/imports | 203 lines, 9668 bytes; only Mathlib imports. |
| Proof placeholders | No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `unsafe` in `PreimageFields/*.lean`. |
| Comparator JSON / metadata YAML | Both parse locally; the selected theorem names, permitted axioms, project authors, source relationship, classification, license, automation, and review status are present. |
| Manuscript snapshot | `source-excerpt.md` records the exact compared definitions and theorem from the private manuscript, identified by full-file SHA-256. |

## Checks after transfer to `pcfawd-formalization`

On 2026-11-12, the project was copied without changing its `.lean` files.
`PreimageFields/`, `PreimageFieldsChallenge.lean`, and
`PreimageFieldsSolution.lean` compare byte-for-byte with the tracked private
package at `pcf` commit `b1ede122e0d538f99dddd3ed88f905819dfae9e9`.
The Lake path dependency and shared packages directory now point to
`../../library` and `../../library/.lake/packages`.

| Check | Result |
| --- | --- |
| `lake build PreimageFields PreimageFieldsChallenge PreimageFieldsSolution` | Passed in `preimage-fields/lean`; 4029 jobs. |
| `lake comparator --config comparator.json --inadvisably-no-sandbox` | Passed in `preimage-fields/lean`: “Lean default kernel accepts the solution” and “Your solution is okay!” This is a macOS diagnostic, not the Linux sandboxed Palomar preflight. |
| Prospective repository source scan | 987 Lean source files, including the new project, have a `module` header in the first 25 lines, valid UTF-8, and at most 10,000 physical lines. No submitted symlink, compiled artifact, or LFS pointer found. The prospective tracked checkout is about 10 MiB. Palomar's own parser scan remains pending. |
| Palomar workflow | `.github/workflows/palomar-preflight-preimage-fields.yml` selects this project and the full verifier at PalomarSubmission commit `14aa8d6b3c2f14a8540605e37144560b9a00e7e7`. It is manual and advisory. |

The current Palomar policy permits a contained path dependency to the
shared `library/` project, and this package's manifest pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The project root is
`preimage-fields/lean`; the contained dependency is `../../library`, and the
shared packages directory is `library/.lake/packages`.

The package is now in `pcfawd-formalization`. The public repository's exact
commit, complete source-file scan, full Linux preflight, rendering, editorial
review, and registration are not claimed by the earlier private checks. A
full preflight must run against the immutable public commit before submission.
