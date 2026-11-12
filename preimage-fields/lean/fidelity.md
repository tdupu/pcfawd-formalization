# Manuscript correspondence, 2026-11-12

Source: `latex/preimage-fields.tex`, SHA-256
`51e8226ddb14855bc171dcf4528768f90cc41c15fc74c6290fbf97263234c5ad`.
The source is the working copy in `pcf`; its relevant definitions and theorem
are preserved in `source-excerpt.md` at this commit (with trailing whitespace
removed). It was compared
directly with the Challenge definitions, the elaborated Solution types, and
the proof dependencies. The review is by an agent, not a human author.

| Source assertion | Lean representation | Finding |
| --- | --- | --- |
| `R` Dedekind, `K = Frac R`, characteristic zero | `IsDedekindDomain R`, `IsFractionRing R K`, `CharZero K` | Match. |
| `X` a variety over `K` | Integral and separated; `X → Spec K` locally of finite type and quasi-compact | Match to the manuscript convention. |
| `φ` finite, surjective | `IsFinite φ`, `Surjective φ` | Match. |
| `φ` a map over `K` | `φ.IsOver (Spec K)` | Explicit in Lean; the manuscript does not state it in the theorem, but its proof uses `K`-linear residue embeddings and a model over `R`. This must be read as an intended condition, not silently omitted. |
| `φ` PCF via normalized branch locus | `Pcf.Palomar.IsNormalizedPCF φ` | Match under the reading “ramification index greater than one” for the source's phrase “positive ramification degree.” The compared existence theorem rules out vacuity of the lift quantifier. |
| `x` closed | `IsClosed {x}` | Match. |
| `K_n(x)` compositum of all conjugates of residue fields over `φ^{-n}(x)` | `inverseImageField K φ x n`, supremum of `ResidueEmbedding.range` | Match. Finiteness of each field is proved separately in `Statement.lean`. |
| One finite `S` before every `n` | `∃ S, S.Finite ∧ ∀ n, ...` | Match. `S` may contain nonprime or zero ideals in Lean; removing them does not change the assertion about nonzero primes. |
| Unramified outside `S` | `IsUnramifiedOutside` using `Algebra.IsUnramifiedIn` of the integral closure | Match to the manuscript's Dedekind ramification criterion. |
| Every finite subextension of `K_∞` is unramified outside one `S` | `thm_ramification_infty` with `FiniteDimensional K L` | Match to the manuscript's definition of ramification in an infinite extension. |

The selected source claim is therefore faithfully represented **under the
two disclosed source readings**: `φ` is over `K`, and the branch condition
means index greater than one. A literal reading that permits arbitrary
scheme endomorphisms is wider than the Lean theorem and wider than the
manuscript proof. The Palomar metadata names this difference. An authorial
wording change to the theorem and branch definition would remove the
ambiguity; the present packaging pass does not edit the active manuscript.

The main proof's dependency path in Lean follows the manuscript's fixed
curve, invariant étale open, arithmetic model, reduced fibre, residue
field and normal-reduction steps. The previously reviewed source map in
`ai/2026-11-10-lean-formalization-loop/fidelity.md` covers supporting
claims. This package selects only the main theorem, its `K_∞` clause,
and the normalization-lift existence theorem. `ex:disconnected` and
`rem:bridy-comparison` are still partial formalizations; the other
supporting lemmas needed for the selected proof are proved.

The manuscript's AI Discussion currently says that no formal proof is
claimed. That sentence predates this Lean project and should be updated
before a revised manuscript is circulated. It does not alter the theorem
statement or the kernel check.
