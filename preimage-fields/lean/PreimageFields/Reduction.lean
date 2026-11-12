/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import PreimageFields.Compositum
public import PreimageFields.Core
public import PreimageFields.Residue
public import Pcf.Palomar.Statement
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Decomposition of `thm:ramification`: the field-theoretic layer

`latex/preimage-fields.tex`, proof of Theorem `thm:ramification`, step "Residue fields"
(l.531–536): every `κ(β)` embeds in a field unramified outside `S`; unramifiedness passes to
`K`-conjugates, subfields and finite composita (Stacks 0EXR). This file states those steps as
separate obligations and the geometric core
`exists_unramifiedOutside_residueEmbedding` (steps R1–R6 of `claims.md`), and proves in
`Statement.lean` that they compose to `thm_ramification`.

Obligations (see `ai/2026-11-10-lean-formalization-loop/decompose.md`); all are proved.
* `isUnramifiedOutside_iSup` — 0EXR, finite composita;
* `ResidueEmbedding.isUnramifiedOutside_range` — independence of the embedding;
* `finite_fiber` — finite morphisms have finite fibres;
* `finiteDimensional_residueField` — `κ(β)` finite over `K` for `β` over a closed point;
* `finite_residueEmbedding`, `finiteDimensional_range` — consequences;
* `exists_unramifiedOutside_residueEmbedding` — the geometric core.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- The base field is unramified everywhere: the integral closure of `R` in `K` is `R`. -/
theorem isUnramifiedOutside_bot [IsDedekindDomain R] [IsFractionRing R K] (S : Set (Ideal R)) :
    IsUnramifiedOutside R (L := ↥(⊥ : IntermediateField K (AlgebraicClosure K))) S := by
  intro 𝔭 _ _ _
  have e₁ : integralClosure R ↥(⊥ : IntermediateField K (AlgebraicClosure K)) ≃ₐ[R]
      integralClosure R K :=
    ((IntermediateField.botEquiv K (AlgebraicClosure K)).restrictScalars R).mapIntegralClosure
  have e₂ : integralClosure R K ≃ₐ[R] R :=
    (Subalgebra.equivOfEq _ _ (IsIntegrallyClosed.integralClosure_eq_bot R K)).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective R K))
  refine isUnramifiedIn_of_algEquiv (e₁.trans e₂).symm ?_
  intro 𝔓 _ _
  infer_instance

/-- **Finite composita** (Stacks 0EXR, in the form used at `preimage-fields.tex` l.535): a finite
compositum of finite extensions unramified outside `S` is unramified outside `S`. By induction
from `isUnramifiedOutside_bot` and `isUnramifiedOutside_sup`. -/
theorem isUnramifiedOutside_iSup [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]
    {ι : Type*} [Finite ι] (L : ι → IntermediateField K (AlgebraicClosure K))
    [∀ i, FiniteDimensional K (L i)] (S : Set (Ideal R))
    (h : ∀ i, IsUnramifiedOutside R (L := L i) S) :
    IsUnramifiedOutside R (L := ↥(⨆ i, L i)) S := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, FiniteDimensional K ↥(⨆ i ∈ s, L i) ∧
      IsUnramifiedOutside R (L := ↥(⨆ i ∈ s, L i)) S by
    have heq : (⨆ i ∈ (Finset.univ : Finset ι), L i) = ⨆ i, L i := by simp
    obtain ⟨-, h'⟩ := key Finset.univ
    rwa [heq] at h'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⨆ i ∈ (∅ : Finset ι), L i) = ⊥ := by simp
    rw [heq]
    exact ⟨inferInstance, isUnramifiedOutside_bot S⟩
  | insert a s _ ih =>
    obtain ⟨hfd, hs⟩ := ih
    rw [Finset.iSup_insert]
    exact ⟨inferInstance, isUnramifiedOutside_sup _ _ S (h a) hs⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Unramifiedness of the image of a `K`-embedding of `κ(β)` does not depend on the embedding:
both images are `K`-isomorphic to `κ(β)` ("passes to conjugates", l.533–534). -/
theorem ResidueEmbedding.isUnramifiedOutside_range [IsDedekindDomain R] [IsFractionRing R K]
    {β : X} (σ₀ σ : ResidueEmbedding K β) (S : Set (Ideal R))
    (h : IsUnramifiedOutside R (L := σ₀.range) S) :
    IsUnramifiedOutside R (L := σ.range) S := by
  let := residueAlgebra K X β
  let τ₀ : X.residueField β →ₐ[K] AlgebraicClosure K := σ₀
  let τ : X.residueField β →ₐ[K] AlgebraicClosure K := σ
  let e : σ₀.range ≃ₐ[K] σ.range :=
    (AlgEquiv.ofInjectiveField τ₀).symm.trans (AlgEquiv.ofInjectiveField τ)
  exact h.of_algEquiv (e.restrictScalars R)

/-- **The geometric core of `thm:ramification`** (`preimage-fields.tex` l.420–536, steps R1–R6 of
`claims.md`): one finite set `S`, chosen before `n`, such that every `κ(β)`, `β ∈ φ⁻ⁿ(x)`, has a
`K`-embedding into `K̄` whose image is unramified outside `S`. -/
theorem exists_unramifiedOutside_residueEmbedding [IsDedekindDomain R] [IsFractionRing R K]
    [CharZero K] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ S : Set (Ideal R), S.Finite ∧ ∀ (n : ℕ) (β : X), (⇑φ)^[n] β = x →
      ∃ σ : ResidueEmbedding K β, IsUnramifiedOutside R (L := σ.range) S :=
  core_of_normalCore R (normalCore R) φ hpcf x hx

end PreimageFields
