/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import PreimageFields.Reduction
public import Pcf.Palomar.Statement
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Statement of `thm:ramification` (`latex/preimage-fields.tex`)

**Proved** (2026-11-11) from the obligations of `PreimageFields.Reduction`, all of which are now
proved; `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Representation choices (see
`ai/2026-11-10-lean-formalization-loop/design.md`):

* *variety over `K`*: integral, separated, finite type (`LocallyOfFiniteType` + `QuasiCompact`)
  over `Spec K`;
* `φ` is a finite surjective `K`-morphism (flag A2: the source does not say "over `K`", its proof
  uses it);
* PCF is `Pcf.Palomar.IsNormalizedPCF` (normalized branch locus, flag A1);
* `S` is chosen before `n` (`∃ S, ∀ n`).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

/-- **Finite ramification** (`latex/preimage-fields.tex`, Theorem `thm:ramification`). Let `R` be a
Dedekind domain whose fraction field `K` has characteristic zero, `X` a variety over `K`,
`φ : X → X` finite, surjective and PCF, and `x ∈ X` a closed point. There is a finite set `S` of
primes of `R` such that `K_n(x)/K` is unramified outside `S` for every `n ≥ 0`. -/
theorem thm_ramification (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ S : Set (Ideal R), S.Finite ∧
      ∀ n : ℕ, IsUnramifiedOutside R (L := inverseImageField K φ x n) S := by
  obtain ⟨S, hS, hcore⟩ := exists_unramifiedOutside_residueEmbedding (R := R) (K := K) φ hpcf x hx
  refine ⟨S, hS, fun n ↦ ?_⟩
  have hfd : ∀ β : {β : X // (⇑φ)^[n] β = x},
      letI := residueAlgebra K X β.1; FiniteDimensional K (X.residueField β.1) :=
    fun β ↦ finiteDimensional_residueField (K := K) φ hx β.2
  have := finite_fiber φ x n
  have : ∀ β : {β : X // (⇑φ)^[n] β = x}, Finite (ResidueEmbedding K β.1) :=
    fun β ↦ finite_residueEmbedding (hfd β)
  have : ∀ (β : {β : X // (⇑φ)^[n] β = x}) (σ : ResidueEmbedding K β.1),
      FiniteDimensional K σ.range := fun β σ ↦ finiteDimensional_range (hfd β) σ
  have : ∀ β : {β : X // (⇑φ)^[n] β = x},
      FiniteDimensional K ↥(⨆ σ : ResidueEmbedding K β.1, σ.range) :=
    fun β ↦ IntermediateField.finiteDimensional_iSup_of_finite
  refine isUnramifiedOutside_iSup _ S fun β ↦ isUnramifiedOutside_iSup _ S fun σ ↦ ?_
  obtain ⟨σ₀, hσ₀⟩ := hcore n β.1 β.2
  exact σ₀.isUnramifiedOutside_range σ S hσ₀

/-- Each inverse-image field `K_n(x)` is finite over `K`. -/
theorem finiteDimensional_inverseImageField {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] {x : X} (hx : IsClosed ({x} : Set X)) (n : ℕ) :
    FiniteDimensional K (inverseImageField K φ x n) := by
  have hfd : ∀ β : {β : X // (⇑φ)^[n] β = x},
      letI := residueAlgebra K X β.1; FiniteDimensional K (X.residueField β.1) :=
    fun β ↦ finiteDimensional_residueField (K := K) φ hx β.2
  have := finite_fiber φ x n
  have : ∀ β : {β : X // (⇑φ)^[n] β = x}, Finite (ResidueEmbedding K β.1) :=
    fun β ↦ finite_residueEmbedding (hfd β)
  have : ∀ (β : {β : X // (⇑φ)^[n] β = x}) (σ : ResidueEmbedding K β.1),
      FiniteDimensional K σ.range := fun β σ ↦ finiteDimensional_range (hfd β) σ
  have : ∀ β : {β : X // (⇑φ)^[n] β = x},
      FiniteDimensional K ↥(⨆ σ : ResidueEmbedding K β.1, σ.range) :=
    fun β ↦ IntermediateField.finiteDimensional_iSup_of_finite
  exact IntermediateField.finiteDimensional_iSup_of_finite

/-- **`thm:ramification`, "in particular" clause**: `K_∞(x)/K` is finitely ramified — one finite
set `S` such that every finite subextension of `K_∞(x)` is unramified outside `S`. -/
theorem thm_ramification_infty (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ S : Set (Ideal R), S.Finite ∧
      ∀ L : IntermediateField K (AlgebraicClosure K), L ≤ inverseImageFieldInfty K φ x →
        FiniteDimensional K L → IsUnramifiedOutside R (L := L) S := by
  obtain ⟨S, hS, h⟩ := thm_ramification R K X φ hpcf x hx
  refine ⟨S, hS, fun L hL hfd ↦ ?_⟩
  have := finiteDimensional_inverseImageField (K := K) φ hx
  -- `L` is generated by a finite set, hence a compact element of the lattice.
  obtain ⟨t, ht⟩ : L.FG := by
    refine L.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ?_)
    exact (Submodule.fg_iff_finiteDimensional _).mpr hfd
  have hc : IsCompactElement L := ht ▸ IntermediateField.adjoin_finset_isCompactElement t
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup (fun n ↦ inverseImageField K φ x n) hL
  have hsub : (⨆ n ∈ s, inverseImageField K φ x n) = ⨆ n : s, inverseImageField K φ x n :=
    iSup_subtype'
  rw [hsub] at hs
  have : FiniteDimensional K ↥(⨆ n : s, inverseImageField K φ x n) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  exact (isUnramifiedOutside_iSup (fun n : s ↦ inverseImageField K φ x n) S
    (fun n ↦ h n)).of_le hs

end PreimageFields
