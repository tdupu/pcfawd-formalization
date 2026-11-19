/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.NuInclusion
public import Pcf.Bounding.GlobalNormalizationMorphism

/-!
# General-carrier full branch inclusion

The first step in extending `paper-p.tex`, `prop:six-inclusions`, from endomorphisms to
finite surjective morphisms of varieties. The source and target normalizations are distinct.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

universe u

variable {X Y : Scheme.{u}}

theorem normalizationMap_mem_schemeCriticalZeroFull_general [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f]
    (g : Palomar.normalization Y ⟶ Palomar.normalization X) [IsDominant g] [QuasiCompact g]
    (hg : g ≫ Palomar.normalizationMap X = Palomar.normalizationMap Y ≫ f)
    (x' : Palomar.normalization Y) (hx' : x' ∈ schemeCriticalZeroFull g) :
    Palomar.normalizationMap Y x' ∈ schemeCriticalZeroFull f := by
  let N := Palomar.normalization Y
  let M := Palomar.normalization X
  let ν := Palomar.normalizationMap Y
  let μ := Palomar.normalizationMap X
  have hgν (z : N) : μ (g z) = f (ν z) := by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f (ν x') ∈ (⊤ : X.Opens) from trivial)
  let V : Y.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let U' : M.Opens := μ ⁻¹ᵁ U
  have hU' : IsAffineOpen U' := hU.preimage μ
  let V' : N.Opens := ν ⁻¹ᵁ V
  have hV' : IsAffineOpen V' := hV.preimage ν
  have hxV : ν x' ∈ V := hfxU
  have hxV' : x' ∈ V' := hxV
  have hV'U' : V' ≤ g ⁻¹ᵁ U' := fun z hz ↦ by
    change μ (g z) ∈ U
    rw [hgν]
    exact hz
  have : Nonempty U := ⟨⟨_, hfxU⟩⟩
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have : Nonempty U' := ⟨⟨g x', hV'U' hxV'⟩⟩
  have : Nonempty V' := ⟨⟨_, hxV'⟩⟩
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff_chart g U' hU' V' hV' hV'U' hxV']
    at hx'
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff_chart f U hU V hV le_rfl hxV]
  by_contra hns
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let A' := Γ(M, U')
  let B' := Γ(N, V')
  let : Algebra A B := (f.appLE U V le_rfl).hom.toAlgebra
  let : Algebra A A' := (μ.appLE U U' le_rfl).hom.toAlgebra
  let : Algebra B B' := (ν.appLE V V' le_rfl).hom.toAlgebra
  let : Algebra A' B' := (g.appLE U' V' hV'U').hom.toAlgebra
  let : Algebra A B' := (μ.appLE U U' le_rfl ≫ g.appLE U' V' hV'U').hom.toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq fun _ ↦ rfl
  have hcomm : μ.appLE U U' le_rfl ≫ g.appLE U' V' hV'U' =
      f.appLE U V le_rfl ≫ ν.appLE V V' le_rfl := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    have key : ∀ (φ₁ φ₂ : N ⟶ X) (_ : φ₁ = φ₂) (e₁ : V' ≤ φ₁ ⁻¹ᵁ U) (e₂ : V' ≤ φ₂ ⁻¹ᵁ U),
        φ₁.appLE U V' e₁ = φ₂.appLE U V' e₂ := by
      rintro φ₁ _ rfl _ _
      rfl
    exact key _ _ hg _ _
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a ↦
    congrArg (fun φ : A ⟶ B' ↦ φ.hom a) hcomm
  have : Algebra.FiniteType A B :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ le_rfl
  have : Algebra.IsIntegral A B := by
    have h := f.isIntegral_app U hU
    rw [← Scheme.Hom.appLE_eq_app] at h
    exact ⟨h⟩
  have : Algebra.IsIntegral B B' := by
    have h := ν.isIntegral_app V hV
    rw [← Scheme.Hom.appLE_eq_app] at h
    exact ⟨h⟩
  have : IsIntegrallyClosed A' := schemeGlobalNormalization_preimage_integrallyClosed X U hU
  have hinj : Function.Injective (algebraMap A' B') :=
    Bounding.appLE_injective_of_dominant g U' V' hV'U'
  have hbir (y : B') : ∃ b s : B, algebraMap B B' s ≠ 0 ∧
      algebraMap B B' s * y = algebraMap B B' b := by
    let η := genericPoint N
    have hηV' : η ∈ V' := ((genericPoint_spec N).mem_open_set_iff V'.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V'))
    let O := Y.presheaf.stalk (ν η)
    let : Algebra B O := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨ν η, hηV'⟩
    have : IsLocalization.AtPrime O (hV.primeIdealOf ⟨ν η, hηV'⟩).asIdeal :=
      hV.isLocalization_stalk ⟨ν η, hηV'⟩
    have h := schemeGlobalNormalizationMap_stalkBirationalAt Y η
    unfold IsStalkBirationalAt at h
    refine @exists_mul_eq_of_isLocalization_of_isFractionRing B O N.functionField B' _ _ _ _ _
      ((@algebraMap _ _ _ _ (stalkFunctionFieldAlgebra N η)).comp
        (ν.stalkMap η).hom).toAlgebra
      (hV.primeIdealOf ⟨ν η, hηV'⟩).asIdeal.primeCompl this h (algebraMap B B')
      (N.germToFunctionField V').hom (N.germToFunctionField_injective V') (fun b ↦ ?_) y
    have e1 := congrArg (fun φ ↦ φ.hom b) (Scheme.Hom.germ_stalkMap ν V η hηV')
    have e2 := congrArg (fun φ ↦ φ.hom ((ν.app V).hom b))
      (N.presheaf.germ_stalkSpecializes (U := V') hηV'
        ((genericPoint_spec N).specializes (Set.mem_univ η)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
    change (N.germToFunctionField V').hom ((ν.appLE V V' le_rfl).hom b) =
      (N.presheaf.stalkSpecializes ((genericPoint_spec N).specializes (Set.mem_univ η))).hom
        ((ν.stalkMap η).hom (Y.presheaf.germ V (ν η) hηV' b))
    rw [Scheme.Hom.appLE_eq_app]
    erw [e1, e2]
  have hq : Algebra.IsUnramifiedAt A (hV.primeIdealOf ⟨ν x', hxV⟩).asIdeal := by
    have h : hV.primeIdealOf ⟨ν x', hxV⟩ ∈ Algebra.unramifiedLocus A B := by
      rw [Algebra.unramifiedLocus_eq_compl_support]
      exact hns
    exact h
  have hP : (hV'.primeIdealOf ⟨x', hxV'⟩).asIdeal.comap (algebraMap B B') =
      (hV.primeIdealOf ⟨ν x', hxV⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := ν) V hV V' hV' le_rfl hxV')
  have h := isUnramifiedAt_of_normalizationSquare (A := A) (B := B) (A' := A') (B' := B') hinj
    hbir _ _ hP
  have h' : hV'.primeIdealOf ⟨x', hxV'⟩ ∈ Algebra.unramifiedLocus A' B' := h
  rw [Algebra.unramifiedLocus_eq_compl_support] at h'
  exact h' hx'

/-- The image of the branch locus of the canonical map between the two normalizations. -/
def schemeBranchZeroNuGeneral [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] : Set X :=
  Palomar.normalizationMap X ''
    schemeBranchZeroFull (schemeGlobalNormalizationMorphism f)

/-- The normalization branch locus is contained in the ordinary branch locus, also when
the source and target are different integral schemes. -/
theorem schemeBranchZeroNuGeneral_subset_schemeBranchZeroFull
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    [QuasiCompact (schemeGlobalNormalizationMorphism f)] :
    schemeBranchZeroNuGeneral f ⊆ schemeBranchZeroFull f := by
  rintro y ⟨z, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨Palomar.normalizationMap Y w,
    normalizationMap_mem_schemeCriticalZeroFull_general f
      (schemeGlobalNormalizationMorphism f)
      (schemeGlobalNormalizationMorphism_comp f) w hw, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← schemeGlobalNormalizationMorphism_comp,
    Scheme.Hom.comp_apply]


end Pcf.PaperP
