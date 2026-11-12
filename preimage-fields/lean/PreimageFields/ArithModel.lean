/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithDefs
public import PreimageFields.ArithModelBridge
public import PreimageFields.ArithModelSpread
public import PreimageFields.ArithModelAbhyankar
public import PreimageFields.ArithModelLocalize
public import PreimageFields.NormalReduction
public import Pcf.Bounding.SchemeExtraction
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The arithmetic model, G2 + G3 of the arithmetic core (`latex/preimage-fields.tex`
l.457–536 with `lem:abhyankar`)

One finite set `S` of primes of `R`, chosen before `n`, such that for every `n` the residue
field of every point of `Ṽₙ` over `a` has a `K`-embedding into `K̄` unramified outside `S`.
Proof (assembled here from the leaves):
* `exists_curveModel`, `exists_uniformEtaleModel` (`ArithModelSpread.lean`, G2, "One arithmetic
  model"): one `s ≠ 0`, a curve model `A ⊆ C` over `R[1/s]`, and finite étale models of all
  `Γ(Wₙ)` over `Spec A[1/t]`; `S = primesDividing s` (`ArithModelLocalize.lean`);
* `exists_prime_of_curveVt` (`ArithModelBridge.lean`): a point `b` of `Ṽₙ` over `a` is a prime
  `P` of the integral closure of `C` in `Γ(Wₙ)`, with `κ(b) → κ(P)` over `K`;
* `residueField_isUnramified_of_etaleModel` (`ArithModelAbhyankar.lean`, G3, "Abhyankar" and
  "Residue fields"): `κ(P)` is finite over `K` and unramified over `R[1/s]`;
* `isUnramifiedOutside_of_away`: hence unramified outside `S` over `R`; embed `κ(P)` in `K̄`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

set_option linter.unusedVariables false in
/-- **G2 + G3** (l.457–536). (`x`, `hx`, `hja` are not used: the conclusion is about `a`.) -/
theorem arithmeticModel (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [IsSeparated (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (U : X.Opens) (hφU : ⇑φ ⁻¹' U ⊆ U)
    (hét : ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale)
    (x : X) (hx : IsClosed ({x} : Set X))
    (C : Type u) [CommRing C] [IsDomain C] [Algebra K C]
    (hCn : IsIntegrallyClosed C) (hCd : ringKrullDim C = 1) (hCf : Algebra.FiniteType K C)
    (j : Spec (.of C) ⟶ X) (a : PrimeSpectrum C) (t : C)
    (hjK : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (ha : a.asIdeal.IsMaximal) (hja : j a = x) (hjU : ∀ v : PrimeSpectrum C, v ≠ a → j v ∈ U)
    (hat : a.asIdeal = Ideal.span {t}) :
    ∃ S : Set (Ideal R), S.Finite ∧ ∀ (n : ℕ) (b : curveVt φ j t n),
      curveVtHom φ j t n b = a →
        letI := curveVtOver K φ j t n
        ∃ τ : ResidueEmbedding K b, FiniteDimensional K τ.range ∧
          IsUnramifiedOutside R (L := τ.range) S := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hat
    have hfield : IsField C := Ring.isField_iff_maximal_bot.mpr (hat ▸ ha)
    have := ringKrullDim_eq_zero_of_isField hfield
    rw [hCd] at this
    exact one_ne_zero this
  have hmax : (Ideal.span {t}).IsMaximal := hat ▸ ha
  obtain ⟨s₀, hs₀, ⟨M₀⟩⟩ := exists_curveModel R C hCd hCf t hmax
  obtain ⟨s, hs, M, hM⟩ := exists_uniformEtaleModel R φ U hφU hét C hCn hCd hCf j a t hjK ha
    hjU hat s₀ hs₀ M₀
  refine ⟨primesDividing s, primesDividing_finite hs, fun n b hb ↦ ?_⟩
  obtain ⟨P, _, hPa, ⟨ψ⟩⟩ := exists_prime_of_curveVt (K := K) φ j t n a b hb
  have : a.asIdeal.IsMaximal := ha
  obtain ⟨hfd, hun⟩ := residueField_isUnramified_of_etaleModel (K := K) M ht (hM n).some
    a.asIdeal hat P hPa
  let _ := curveVtOver K φ j t n
  let _ := residueAlgebra K (curveVt φ j t n) b
  let _ := primeResidueAlgebra K P
  let _ : Algebra R P.ResidueField := ((algebraMap K _).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K P.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  let O := awaySubalgebra K s hs
  let _ : Algebra O P.ResidueField := ((algebraMap K _).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K P.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  have hS : IsUnramifiedOutside R (L := P.ResidueField) (primesDividing s) :=
    isUnramifiedOutside_of_away hs P.ResidueField hun
  let τP : P.ResidueField →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let σP : ResidueEmbedding K (show curveVt φ j t n from b) := τP.comp ψ
  have : FiniteDimensional K τP.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.toLinearEquiv (AlgHom.equivFieldRange τP))
  have hP' : IsUnramifiedOutside R (L := τP.fieldRange) (primesDividing s) :=
    hS.of_algEquiv ((AlgHom.equivFieldRange τP).restrictScalars R)
  have hle : σP.range ≤ τP.fieldRange := by
    rintro _ ⟨y, rfl⟩
    exact ⟨ψ y, rfl⟩
  have : FiniteDimensional K σP.range :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  exact ⟨σP, this, hP'.of_le hle⟩

end PreimageFields
