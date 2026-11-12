/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelDefs

/-!
# Points of `Ṽₙ` as primes of an integral closure

`Ṽₙ` is the relative normalization of `V = Spec C` in `Wₙ`, hence (`V` affine)
`Spec` of the integral closure of `C` in `Γ(Wₙ)` (Mathlib `Scheme.Hom.normalizationObjIso`,
Stacks `035H`). A point `b` of `Ṽₙ` over `a` gives a prime `P` of that integral closure over
`a`, with a `K`-algebra map `κ(b) → κ(P)` (all proved).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable {C : Type u} [CommRing C]

/-- **Points of a relative normalization over an affine base are primes of an integral
closure.** For `f : W → Spec C` (quasi-compact, quasi-separated) and a point `b` of the
normalization, there is a prime `P` of the integral closure of `C` in `Γ(W)` over the image of
`b`, with a ring map `κ(b) → κ(P)` compatible with the maps from `C`. Proof: the chart
`Spec(integralClosure Γ(Spec C) Γ(W))` of `Scheme.Hom.normalizationOpenCover` at the affine open
`⊤` covers the normalization (`fromNormalization_preimage`); take `P` from a preimage `q` of
`b` and `κ(b) → κ(q)` the residue field map of the chart. -/
theorem exists_prime_residueField_of_normalization {W : Scheme.{u}} (f : W ⟶ Spec (.of C))
    [QuasiCompact f] [QuasiSeparated f] (b : f.normalization) :
    letI : Algebra C Γ(W, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of C)).inv.hom).toAlgebra
    ∃ (P : Ideal (integralClosure C Γ(W, ⊤))) (_ : P.IsPrime),
      P.comap (algebraMap C (integralClosure C Γ(W, ⊤))) = (f.fromNormalization b).asIdeal ∧
      ∃ ψ : f.normalization.residueField b ⟶ .of P.ResidueField,
        Spec.preimage (f.normalization.fromSpecResidueField b ≫ f.fromNormalization) ≫ ψ =
          CommRingCat.ofHom ((algebraMap (integralClosure C Γ(W, ⊤)) P.ResidueField).comp
            (algebraMap C _)) := by
  let _ : Algebra C Γ(W, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of C)).inv.hom).toAlgebra
  let ΓC := Γ(Spec (.of C), ⊤)
  let _ : Algebra ΓC Γ(W, ⊤) := (f.app ⊤).hom.toAlgebra
  let ιC : C ≃+* ΓC := (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra C ΓC := ιC.toRingHom.toAlgebra
  have : IsScalarTower C ΓC Γ(W, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral C ΓC :=
    Algebra.IsIntegral.of_surjective (Algebra.ofId C ΓC) ιC.surjective
  have hset : ∀ x : Γ(W, ⊤), IsIntegral ΓC x ↔ IsIntegral C x :=
    fun x ↦ ⟨fun h ↦ isIntegral_trans (A := ΓC) x h, fun h ↦ h.tower_top⟩
  let Ñ' := integralClosure ΓC Γ(W, ⊤)
  let e : Ñ' ≃+* integralClosure C Γ(W, ⊤) :=
    { toFun := fun x ↦ ⟨x.1, (hset x.1).1 x.2⟩
      invFun := fun x ↦ ⟨x.1, (hset x.1).2 x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let U' : (Spec (.of C)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let g₀ : Spec (.of Ñ') ⟶ f.normalization := f.normalizationOpenCover.f U'
  have hb : b ∈ Set.range g₀ := by
    have hb' : b ∈ f.fromNormalization ⁻¹ᵁ U'.1 := trivial
    rw [f.fromNormalization_preimage U'] at hb'
    exact hb'
  obtain ⟨q, rfl⟩ := hb
  let d : ΓC ⟶ CommRingCat.of Ñ' := f.normalizationDiagramMap.app (.op ⊤)
  let i : CommRingCat.of C ⟶ ΓC := (Scheme.ΓSpecIso (.of C)).inv
  have hg : g₀ ≫ f.fromNormalization = Spec.map d ≫ Spec.map i := by
    have h := f.ι_fromNormalization U'
    simp only [U', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
    exact h
  let q' : PrimeSpectrum Ñ' := q
  let P : Ideal (integralClosure C Γ(W, ⊤)) := q'.asIdeal.comap e.symm.toRingHom
  have hq : q'.asIdeal = P.comap e.toRingHom := by
    ext y
    simp [P]
  have hcomp : ∀ c : C, e (algebraMap ΓC Ñ' (i c)) = algebraMap C _ c := fun _ ↦ rfl
  refine ⟨P, inferInstance, ?_, ?_⟩
  · have hpt : f.fromNormalization (g₀ q) = (Spec.map i) ((Spec.map d) q) := by
      rw [← Scheme.Hom.comp_apply, hg]
      rfl
    rw [hpt]
    ext c
    change algebraMap C _ c ∈ P ↔ d (i c) ∈ q'.asIdeal
    simp only [P, Ideal.mem_comap]
    rw [← hcomp c]
    simp
    rfl
  · let ρ := g₀.residueFieldMap q
    let σ := Scheme.Spec.residueFieldIso (.of Ñ') q'
    let τ := Ideal.ResidueField.map q'.asIdeal P e.toRingHom hq
    refine ⟨ρ ≫ σ.hom ≫ CommRingCat.ofHom τ, ?_⟩
    let alg := CommRingCat.ofHom (algebraMap Ñ' q'.asIdeal.ResidueField)
    have h3 : (Spec (.of Ñ')).fromSpecResidueField q' = Spec.map σ.inv ≫ Spec.map alg :=
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of Ñ') q').symm
    have key : Spec.preimage (f.normalization.fromSpecResidueField (g₀ q) ≫ f.fromNormalization)
        ≫ ρ = i ≫ d ≫ alg ≫ σ.inv := by
      apply Spec.map_injective
      simp only [Spec.map_comp, Spec.map_preimage]
      rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, hg, h3]
      simp only [Category.assoc]
    rw [reassoc_of% key]
    simp only [Iso.inv_hom_id_assoc]
    ext c
    change τ (algebraMap Ñ' q'.asIdeal.ResidueField (d.hom (i.hom c))) = _
    exact (Ideal.ResidueField.map_algebraMap q'.asIdeal P e.toRingHom hq _).trans
      (congrArg (algebraMap _ P.ResidueField) (hcomp c))

/-- `exists_prime_residueField_of_normalization` as a `K`-algebra map, for the normalization
viewed over `Spec K` through `Spec C`. -/
theorem exists_prime_algHom_of_normalization (K : Type u) [Field K] [Algebra K C]
    {W : Scheme.{u}} (f : W ⟶ Spec (.of C)) [QuasiCompact f] [QuasiSeparated f]
    (b : f.normalization) :
    letI : Algebra C Γ(W, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of C)).inv.hom).toAlgebra
    ∃ (P : Ideal (integralClosure C Γ(W, ⊤))) (_ : P.IsPrime),
      P.comap (algebraMap C (integralClosure C Γ(W, ⊤))) = (f.fromNormalization b).asIdeal ∧
      letI : f.normalization.Over (Spec (.of K)) :=
        ⟨f.fromNormalization ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))⟩
      letI := residueAlgebra K f.normalization b
      letI := primeResidueAlgebra K P
      Nonempty (f.normalization.residueField b →ₐ[K] P.ResidueField) := by
  let _ : Algebra C Γ(W, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of C)).inv.hom).toAlgebra
  obtain ⟨P, hP, hcomap, ψ, hψ⟩ := exists_prime_residueField_of_normalization f b
  refine ⟨P, hP, hcomap, ?_⟩
  let _ : f.normalization.Over (Spec (.of K)) :=
    ⟨f.fromNormalization ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))⟩
  let _ := residueAlgebra K f.normalization b
  let _ := primeResidueAlgebra K P
  have hpre : Spec.preimage (f.normalization.fromSpecResidueField b ≫
      (f.normalization ↘ Spec (.of K))) = CommRingCat.ofHom (algebraMap K C) ≫
      Spec.preimage (f.normalization.fromSpecResidueField b ≫ f.fromNormalization) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc]
    rfl
  refine ⟨{ ψ.hom with commutes' := fun k ↦ ?_ }⟩
  have h1 := congrArg (fun g ↦ g.hom (algebraMap K C k)) hψ
  change ψ.hom ((Spec.preimage (f.normalization.fromSpecResidueField b ≫
      (f.normalization ↘ Spec (.of K)))).hom k) = _
  rw [hpre]
  exact h1

variable {K : Type u} [Field K] {X : Scheme.{u}} [Algebra K C]

/-- **Points of `Ṽₙ` over `a` are primes of `integralClosure C Γ(Wₙ)` over `a`**, with a
`K`-algebra map of residue fields `κ(b) → κ(P)`.

Proof: `exists_prime_algHom_of_normalization` for `curveWHom`. -/
theorem exists_prime_of_curveVt (φ : X ⟶ X) [IsFinite φ] (j : Spec (.of C) ⟶ X) (t : C)
    (n : ℕ) (a : PrimeSpectrum C) (b : curveVt φ j t n) (hb : curveVtHom φ j t n b = a) :
    ∃ (P : Ideal (integralClosure C (curveWRing φ j t n))) (_ : P.IsPrime),
      P.comap (algebraMap C (integralClosure C (curveWRing φ j t n))) = a.asIdeal ∧
      letI := curveVtOver K φ j t n
      letI := residueAlgebra K (curveVt φ j t n) b
      letI := primeResidueAlgebra K P
      Nonempty ((curveVt φ j t n).residueField b →ₐ[K] P.ResidueField) := by
  have := exists_prime_algHom_of_normalization K (curveWHom φ j t n) b
  rw [show (curveWHom φ j t n).fromNormalization b = a from hb] at this
  exact this

end PreimageFields
