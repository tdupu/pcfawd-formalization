/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ExamplesSchemePCF
public import PreimageFields.Statement

/-!
# The characteristic hypothesis of `thm:ramification` cannot be dropped

`latex/preimage-fields.tex`, Example `ex:nonnormal-charp`, bundled: for `K = 𝔽_p(c)`,
`R = 𝔽_p[c]`, the scheme `X = Spec(K + hK[z])`, the map `φ` induced by `z ↦ c z^{p+1}` and the
closed fixed point `x`, every hypothesis of `PreimageFields.thm_ramification` holds except
`CharZero K`, and its conclusion fails.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace PreimageFields.Examples.NonnormalCharP

variable (p : ℕ) [Fact p.Prime]

/-- **`ex:nonnormal-charp`, bundled.** `X` is integral, separated, of finite type and
quasi-compact over `K = 𝔽_p(c)`; `φ` is finite, surjective, over `K` and normalized-PCF; `x` is a
closed point fixed by `φ`; yet no finite set `S` of primes of `𝔽_p[c]` makes every `K_n(x)/K`
unramified outside `S`. -/
theorem charP_counterexample :
    IsIntegral (Xs p) ∧ IsSeparated (Xs p ↘ Spec (.of (K p))) ∧
      LocallyOfFiniteType (Xs p ↘ Spec (.of (K p))) ∧ QuasiCompact (Xs p ↘ Spec (.of (K p))) ∧
      IsFinite (phi p) ∧ Surjective (phi p) ∧ (phi p).IsOver (Spec (.of (K p))) ∧
      Pcf.Palomar.IsNormalizedPCF (phi p) ∧ IsClosed ({x p} : Set (Xs p)) ∧
      (phi p) (x p) = x p ∧
      ¬ ∃ S : Set (Ideal (ZMod p)[X]), S.Finite ∧
        ∀ n : ℕ, IsUnramifiedOutside (ZMod p)[X] (L := inverseImageField (K p) (phi p) (x p) n) S :=
  ⟨isIntegral_Xs p, isSeparated_Xs p, inferInstance, quasiCompact_Xs p, inferInstance,
    inferInstance, inferInstance, isNormalizedPCF_phi p, isClosed_x p, phi_x p,
    not_exists_finite_unramifiedOutside p⟩

end PreimageFields.Examples.NonnormalCharP
