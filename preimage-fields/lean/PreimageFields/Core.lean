/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import PreimageFields.CoreDefs
public import PreimageFields.NormalReduction
public import PreimageFields.Residue
public import PreimageFields.Finiteness
public import PreimageFields.GoodOpen
public import PreimageFields.Curve
public import PreimageFields.Fibers
public import PreimageFields.ArithModel
public import Pcf.Palomar.Statement
public import Pcf.Bounding.SchemeExtraction
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The geometric core of `thm:ramification`, decomposed (Layer 2)

`latex/preimage-fields.tex`, proof of Theorem `thm:ramification` (l.408–536). See
`ai/2026-11-10-lean-formalization-loop/decompose.md`, Layer 2.

* `CoreConclusion` — one finite `S`, chosen before `n`, such that every `κ(β)`, `β ∈ φ⁻ⁿ(x)`,
  has a `K`-embedding into `K̄` unramified outside `S`.
* `core_of_normalCore` (R1, "Reduction to normal X") — from the normal case.
* `dimZeroCore` (R2) — `X` a point.
* `lem_good_open`, `lem_curve` — Lemmas `lem:good-open` and `lem:curve`, in the existential form
  the proof uses.
* `arithmeticCurveCore` (G2–G4: "One arithmetic model", "Abhyankar", "Residue fields", with
  `lem:fibers` and `lem:abhyankar`) — the conclusion from the open set and the curve.

`normalCore` and `posDimNormalCore` are **proved** from these; the leaves are proved in their
own files.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]

variable [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]

/-- **R2, dimension zero** (l.437–440): `X = Spec κ(x)`, `K_n(x)` is the Galois closure of
`κ(x)`, unramified outside the finitely many primes ramified in `κ(x)`. -/
theorem dimZeroCore {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [Subsingleton X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [φ.IsOver (Spec (.of K))] (x : X) :
    CoreConclusion R (K := K) φ x := by
  have hx : IsClosed ({x} : Set X) := by
    rw [show ({x} : Set X) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ Set.mem_singleton_iff.2 (Subsingleton.elim y x)]
    exact isClosed_univ
  have hfd := finiteDimensional_residueField (K := K) φ hx (n := 0) (β := x) rfl
  let := residueAlgebra K X x
  have : FiniteDimensional K (X.residueField x) := hfd
  let τ : X.residueField x →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let σ : ResidueEmbedding K x := τ
  have : FiniteDimensional K σ.range := finiteDimensional_range hfd σ
  obtain ⟨S, hS, hun⟩ := exists_finite_isUnramifiedOutside (R := R) σ.range
  refine ⟨S, hS, fun n β _ ↦ ?_⟩
  obtain rfl : β = x := Subsingleton.elim _ _
  exact ⟨σ, hun⟩

/-- **G2–G4** (l.457–536, with `lem:fibers` and `lem:abhyankar`): from an invariant étale open `U`
and a curve through `x` meeting `X ∖ U` only at `a`, the conclusion. -/
theorem arithmeticCurveCore {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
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
    CoreConclusion R (K := K) φ x := by
  obtain ⟨S, hS, hA⟩ := arithmeticModel R φ U hφU hét x hx C hCn hCd hCf j a t hjK ha hja hjU hat
  refine ⟨S, hS, fun n β hβ ↦ ?_⟩
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hat
    have hfield : IsField C := Ring.isField_iff_maximal_bot.mpr (hat ▸ ha)
    have := ringKrullDim_eq_zero_of_isField hfield
    rw [hCd] at this
    exact one_ne_zero this
  obtain ⟨b, hb, hemb⟩ := lem_fibers φ j hjK a t ht ha hat x hja n β hβ
  obtain ⟨τ, hτfd, hτ⟩ := hA n b hb
  obtain ⟨σ, hle⟩ := hemb τ
  have : FiniteDimensional K σ.range :=
    finiteDimensional_range (finiteDimensional_residueField φ hx hβ) σ
  exact ⟨σ, hτ.of_le hle⟩

/-- The normal, positive-dimensional case, **proved** from `lem_good_open`, `lem_curve` and
`arithmeticCurveCore` (l.442–456: "Geometric data"). -/
theorem posDimNormalCore {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [IsSeparated (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))] [Nontrivial X]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    CoreConclusion R (K := K) φ x := by
  obtain ⟨U, hUne, hφU, hét⟩ := lem_good_open (K := K) φ hpcf
  have hZ : IsClosed ((U : Set X)ᶜ) := U.isOpen.isClosed_compl
  have hZX : (U : Set X)ᶜ ≠ Set.univ := by
    intro h
    obtain ⟨y, hy⟩ := hUne
    exact (Set.eq_univ_iff_forall.1 h y) hy
  obtain ⟨C, _, _, _, hCn, hCd, hCf, j, a, t, hjK, ha, hja, hjZ, hat⟩ :=
    lem_curve (K := K) _ hZ hZX x hx
  exact arithmeticCurveCore R φ U hφU hét x hx C hCn hCd hCf j a t hjK ha hja
    (fun v hv ↦ not_not.1 (hjZ v hv)) hat

/-- The normal case, **proved**: dimension zero (`X` a point) or positive dimension. -/
theorem normalCore : NormalCore R K := by
  unfold NormalCore
  intro X _ _ _ _ _ _ φ _ _ _ hpcf x hx
  rcases subsingleton_or_nontrivial X with _ | _
  · exact dimZeroCore R φ x
  · exact posDimNormalCore R φ hpcf x hx

end PreimageFields
