/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.Polynomial
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Pcf.Bounding.SchemeExtraction

/-!
# Stacks 0F32, ring-theoretic core for finite maps onto normal domains

Let `A → B` be a finite injective map of domains with `A` Noetherian and integrally closed. For
every `A`-algebra `R`, the map `Spec (R ⊗[A] B) → Spec R` is open.

Proof: the image of `D(x)`, `x = ∑ rⱼ ⊗ bⱼ`, is the preimage under `Spec R → Spec P`,
`P = A[tⱼ]`, `tⱼ ↦ rⱼ`, of the image of `D(∑ tⱼ ⊗ bⱼ) ⊆ Spec (P ⊗[A] B)` (fibre criterion; a
field extension is faithfully flat). The latter is open: `P` is a Noetherian integrally closed
domain and `P ⊗[A] B = B[tⱼ]` is a domain finite over it, so going down (Stacks 00H8) and
Chevalley (Stacks 00I1) apply.
-/

@[expose] public section

open TensorProduct PrimeSpectrum

namespace PreimageFields.Stacks0F32

/-- A polynomial ring in finitely many variables over an integrally closed domain is integrally
closed. -/
theorem isIntegrallyClosed_mvPolynomial_fin (A : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] : ∀ n, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | n + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin A n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (A σ : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Fintype σ] : IsIntegrallyClosed (MvPolynomial σ A) := by
  have := isIntegrallyClosed_mvPolynomial_fin A (Fintype.card σ)
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv A (Fintype.equivFin σ)).symm.toRingEquiv

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Fibre criterion: `p` lies in the image of `D(x) ⊆ Spec (R ⊗[A] B)` iff `x` is not nilpotent
in `κ(p) ⊗[A] B`. -/
theorem mem_image_comap_basicOpen_iff {R : Type*} [CommRing R] [Algebra A R]
    (x : R ⊗[A] B) (p : PrimeSpectrum R) :
    p ∈ comap (algebraMap R (R ⊗[A] B)) '' basicOpen x ↔
      ¬ IsNilpotent (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom A R p.asIdeal.ResidueField) (AlgHom.id A B) x) := by
  rw [mem_image_comap_basicOpen]
  let e : (R ⊗[A] B) ⊗[R] p.asIdeal.ResidueField ≃ₐ[R] p.asIdeal.ResidueField ⊗[A] B :=
    (Algebra.TensorProduct.comm R _ _).trans
      (Algebra.TensorProduct.cancelBaseChange A R R p.asIdeal.ResidueField B)
  rw [← IsNilpotent.map_iff e.injective]
  have : (e.toAlgHom.comp (IsScalarTower.toAlgHom R (R ⊗[A] B) _)).restrictScalars A =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R p.asIdeal.ResidueField)
        (AlgHom.id A B) := by
    ext <;> simp [e, Algebra.smul_def]
  exact not_congr (iff_of_eq (congrArg IsNilpotent (DFunLike.congr_fun this x)))

/-- Tensoring with a field extension is injective. -/
theorem injective_map_of_field {k K : Type*} [Field k] [Field K] [Algebra A k] [Algebra A K]
    (j : k →ₐ[A] K) : Function.Injective (Algebra.TensorProduct.map j (AlgHom.id A B)) := by
  let : Algebra k K := j.toRingHom.toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.mpr j.toRingHom.injective)
  refine Function.LeftInverse.injective
    (g := TensorProduct.map ((ρ.restrictScalars A)) (LinearMap.id (R := A) (M := B))) ?_
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    have : ρ (j a) = a := LinearMap.congr_fun hρ a
    simp [this]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Images of basic opens are compatible with base change along `ψ : R₁ → R₂`. -/
theorem mem_image_comap_basicOpen_map_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra A R₁] [Algebra A R₂] (ψ : R₁ →ₐ[A] R₂) (u : R₁ ⊗[A] B) (p : PrimeSpectrum R₂) :
    p ∈ comap (algebraMap R₂ (R₂ ⊗[A] B)) ''
        basicOpen (Algebra.TensorProduct.map ψ (AlgHom.id A B) u) ↔
      comap ψ.toRingHom p ∈ comap (algebraMap R₁ (R₁ ⊗[A] B)) '' basicOpen u := by
  rw [mem_image_comap_basicOpen_iff, mem_image_comap_basicOpen_iff]
  let q := comap ψ.toRingHom p
  let j : q.asIdeal.ResidueField →ₐ[A] p.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ q.asIdeal p.asIdeal ψ rfl
  rw [← IsNilpotent.map_iff (injective_map_of_field (B := B) j)]
  have key : ∀ y : R₁ ⊗[A] B,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R₂ _) (AlgHom.id A B)
        (Algebra.TensorProduct.map ψ (AlgHom.id A B) y) =
      Algebra.TensorProduct.map j (AlgHom.id A B)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R₁ _) (AlgHom.id A B) y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      congr 1
      exact (Ideal.ResidueField.map_algebraMap q.asIdeal p.asIdeal ψ.toRingHom rfl a).symm
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [key]

/-- **Stacks 0F32**, ring-theoretic core in the finite case: for `A → B` finite injective, `A` a
Noetherian integrally closed domain and `B` a domain, every base change
`Spec (R ⊗[A] B) → Spec R` is open. -/
theorem isOpenMap_comap_tensorProduct [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [IsDomain B] [FaithfulSMul A B] [Module.Finite A B] (R : Type*) [CommRing R] [Algebra A R] :
    IsOpenMap (comap (algebraMap R (R ⊗[A] B))) := by
  classical
  intro U hU
  wlog hU' : ∃ f, U = SetLike.coe (basicOpen f) generalizing U
  · rw [eq_biUnion_of_isOpen hU, Set.image_iUnion₂]
    exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ this _ (basicOpen _).isOpen ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := hU'
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset x
  let P := MvPolynomial S A
  have : IsIntegrallyClosed P := isIntegrallyClosed_mvPolynomial A S
  let ψ : P →ₐ[A] R := MvPolynomial.aeval fun j ↦ j.1.1
  let u : P ⊗[A] B := ∑ j : S, MvPolynomial.X j ⊗ₜ j.1.2
  have hu : Algebra.TensorProduct.map ψ (AlgHom.id A B) u = x := by
    rw [hS, ← Finset.sum_attach S]
    simp only [u, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    erw [MvPolynomial.aeval_X]
  let e : P ⊗[A] B ≃ₐ[A] MvPolynomial S B :=
    ((Algebra.TensorProduct.comm A P B).trans
      ((MvPolynomial.algebraTensorAlgEquiv A B).restrictScalars A))
  have : IsDomain (P ⊗[A] B) := e.toMulEquiv.isDomain _
  have : FaithfulSMul P (P ⊗[A] B) := by
    refine (faithfulSMul_iff_algebraMap_injective P (P ⊗[A] B)).mpr ?_
    exact Algebra.TensorProduct.includeLeft_injective (S := A)
      (FaithfulSMul.algebraMap_injective A B)
  have : Algebra.IsIntegral P (P ⊗[A] B) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hopen := isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := P) (S := P ⊗[A] B) _
    (basicOpen u).isOpen
  convert hopen.preimage (continuous_comap ψ.toRingHom) using 1
  ext p
  rw [← hu]
  exact mem_image_comap_basicOpen_map_iff ψ u p

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Scheme form of `isOpenMap_comap_tensorProduct`: `Spec B → Spec A` is universally open. -/
theorem universallyOpen_Spec_map {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [IsDomain B] (hinj : Function.Injective φ.hom)
    (hfin : φ.hom.Finite) : UniversallyOpen (Spec.map φ) := by
  refine ⟨MorphismProperty.universally_mk' _ _ fun {T} g _ ↦ ?_⟩
  wlog hT : ∃ R, T = Spec R generalizing T
  · refine (IsZariskiLocalAtTarget.iff_of_openCover T.affineCover).mpr fun i ↦ ?_
    refine (MorphismProperty.cancel_left_of_respectsIso _
      ((pullbackRightPullbackFstIso ..).inv ≫ (pullbackSymmetry ..).hom) _).mp ?_
    simpa [Scheme.Cover.pullbackHom] using! this _ _ ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hT
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  algebraize [φ.hom, ψ.hom]
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  refine (MorphismProperty.cancel_left_of_respectsIso _ (pullbackSpecIso A R B).inv _).mp ?_
  convert_to! topologically _ (Spec.map <| CommRingCat.ofHom (algebraMap R (TensorProduct A R B)))
  · exact pullbackSpecIso_inv_fst ..
  exact isOpenMap_comap_tensorProduct (A := A) (B := B) R

/-- Over an affine open `U`, the restriction `f ∣_ U` is `Spec` of `f.app U` up to the
canonical isomorphisms. -/
theorem morphismRestrict_eq_isoSpec {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    f ∣_ U = hV.isoSpec.hom ≫ Spec.map (f.app U) ≫ hU.isoSpec.inv := by
  rw [← cancel_mono U.ι, morphismRestrict_ι, Category.assoc, Category.assoc,
    IsAffineOpen.isoSpec_inv_ι, Scheme.Hom.app_eq_appLE,
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV, ← Category.assoc,
    IsAffineOpen.isoSpec_hom_fromSpec]

/-- **Stacks 0F32** (special case): a finite dominant morphism from an integral scheme onto a
locally Noetherian normal integral scheme is universally open. -/
theorem universallyOpen_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IsIntegral X] [IsIntegral Y] [Pcf.IsNormalScheme Y] [IsLocallyNoetherian Y]
    [IsDominant f] : UniversallyOpen f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  refine ⟨U, hyU, ?_⟩
  let W : Y.affineOpens := ⟨U, hU⟩
  let V : X.affineOpens := Pcf.finitePreimageAffine f W
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := by
    obtain ⟨_, hx, x, rfl⟩ := f.denseRange.inter_open_nonempty U U.isOpen ⟨y, hyU⟩
    exact ⟨⟨x, hx⟩⟩
  have : IsIntegrallyClosed Γ(Y, U) := Pcf.IsNormalScheme.component_integrallyClosed W
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian W
  have hinj : Function.Injective (f.app U).hom := by
    let : Algebra Γ(Y, W) Γ(X, V) := (f.app U).hom.toAlgebra
    exact (faithfulSMul_iff_algebraMap_injective Γ(Y, W) Γ(X, V)).mp
      (Pcf.faithfulSMul_finitePreimageAffine f W)
  have hfin : (f.app U).hom.Finite := Pcf.moduleFinite_finitePreimageAffine f W
  have := universallyOpen_Spec_map (f.app U) hinj hfin
  rw [morphismRestrict_eq_isoSpec f hU V.2]
  infer_instance

end PreimageFields.Stacks0F32
