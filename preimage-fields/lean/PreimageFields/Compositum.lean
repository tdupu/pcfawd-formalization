/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Unramified.Locus

/-!
# Binary composita of extensions unramified outside `S` (Stacks 0EXR, binary case)

Used by `PreimageFields.isUnramifiedOutside_iSup`. Proof plan:
`ai/2026-11-10-lean-formalization-loop/decompose.md`, "Plan for `isUnramifiedOutside_iSup`".

For a prime `P` of `O_L`, `L = L₁ ⊔ L₂`, over `𝔭 ∉ S`, let `A = O_{L₁} O_{L₂} ⊆ O_L`.
`A` is unramified at `Q = P ∩ A` (a quotient of a tensor product of unramified algebras near `Q`),
so `A_Q` is a DVR, hence equal to `(O_L)_P`.
-/

@[expose] public section

universe u

namespace PreimageFields

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

open TensorProduct IsLocalRing


/-- A subalgebra `B` of a field `L` such that every element of `L` has a nonzero `R`-multiple
in `B` has fraction field `L`. -/
theorem isFractionRing_of_forall_smul_mem {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (B : Subalgebra R L) (hB : ∀ x : L, ∃ r : R, r ≠ 0 ∧ algebraMap R L r * x ∈ B)
    (hinj : Function.Injective (algebraMap R L)) : IsFractionRing B L := by
  refine IsFractionRing.of_field B L (fun z ↦ ?_)
  obtain ⟨r, hr, hz⟩ := hB z
  refine ⟨⟨_, hz⟩, algebraMap R B r, ?_⟩
  have : algebraMap R L r ≠ 0 := (map_ne_zero_iff _ hinj).mpr hr
  change z = _ / algebraMap R L r
  field_simp
  rfl

/-- A domain finite over a Dedekind domain `R` and unramified at a prime `Q` over a nonzero prime
`𝔭` of `R` is a DVR at `Q`: its maximal ideal is `𝔭`, which is principal in `R_𝔭`. -/
theorem isDiscreteValuationRing_of_isUnramifiedAt {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsDedekindDomain R] [IsDomain A] [FaithfulSMul R A] [Module.Finite R A]
    {𝔭 : Ideal R} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (Q : Ideal A) [Q.IsPrime] [Q.LiesOver 𝔭]
    [Algebra.IsUnramifiedAt R Q] : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 Q
  have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔭
  let := Localization.AtPrime.algebraOfLiesOver 𝔭 Q
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq R 𝔭 Q).mp inferInstance).2
  suffices (maximalIdeal (Localization.AtPrime Q)).IsPrincipal from
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime Q)
      (IsLocalization.AtPrime.not_isField A hQ (Localization.AtPrime Q))).out 5 1).mp this
  rw [← hmap, IsScalarTower.algebraMap_eq R (Localization.AtPrime 𝔭) (Localization.AtPrime Q),
    ← Ideal.map_map]
  infer_instance


open IsLocalization in
/-- Let `A ⊆ O_L` be a finite `R`-subalgebra with fraction field `L`, and `P` a prime of `O_L` over
a nonzero prime `𝔭`. If `A` is unramified at `Q = P ∩ A`, then `A_Q` is a DVR, hence integrally
closed, so `A_Q = (O_L)_P` and `O_L` is unramified at `P`. -/
theorem isUnramifiedAt_of_subalgebra {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    (A : Subalgebra R L) (hA : A ≤ integralClosure R L) [Module.Finite R A]
    (hfrac : ∀ x : L, ∃ r : R, r ≠ 0 ∧ algebraMap R L r * x ∈ A)
    {𝔭 : Ideal R} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (P : Ideal (integralClosure R L)) [P.IsPrime] [P.LiesOver 𝔭]
    (Q : Ideal A) [Q.IsPrime] (hQ : Q = P.comap (Subalgebra.inclusion hA))
    [Algebra.IsUnramifiedAt R Q] :
    Algebra.IsUnramifiedAt R P := by
  have : Q.LiesOver 𝔭 := Ideal.LiesOver.of_eq_comap 𝔭 _ hQ
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr
    (fun x y h ↦ hinj (by rw [IsScalarTower.algebraMap_apply R A L, h,
      ← IsScalarTower.algebraMap_apply]))
  have hDVR := isDiscreteValuationRing_of_isUnramifiedAt h𝔭 Q
  have hfracA := isFractionRing_of_forall_smul_mem A hfrac hinj
  have hfracO := isFractionRing_of_forall_smul_mem (integralClosure R L)
    (fun x ↦ (hfrac x).imp fun r ⟨hr, h⟩ ↦ ⟨hr, hA h⟩) hinj
  let : Algebra (Localization.AtPrime Q) L := localizationAlgebraOfSubmonoidLe _ L Q.primeCompl
    (nonZeroDivisors A) Q.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime Q) L :=
    localization_isScalarTower_of_submonoid_le _ L _ _ Q.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime Q) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl _ L
  let : Algebra (Localization.AtPrime P) L := localizationAlgebraOfSubmonoidLe _ L P.primeCompl
    (nonZeroDivisors (integralClosure R L)) P.primeCompl_le_nonZeroDivisors
  have : IsScalarTower (integralClosure R L) (Localization.AtPrime P) L :=
    localization_isScalarTower_of_submonoid_le _ L _ _ P.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime P) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ L
  have : IsScalarTower R (Localization.AtPrime Q) L := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime Q), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
  let φ : Localization.AtPrime Q →ₐ[R] Localization.AtPrime P :=
    Localization.localAlgHom Q P (Subalgebra.inclusion hA) hQ
  have hφ : (algebraMap (Localization.AtPrime P) L).comp φ.toRingHom =
      algebraMap (Localization.AtPrime Q) L := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ,
      Localization.localAlgHom_apply, Localization.localRingHom_to_map]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rfl
  have hφ' (y) : algebraMap (Localization.AtPrime P) L (φ y) =
      algebraMap (Localization.AtPrime Q) L y := congr($hφ y)
  have hCL := IsFractionRing.injective (Localization.AtPrime P) L
  have hAL := IsFractionRing.injective (Localization.AtPrime Q) L
  have key (o : integralClosure R L) : ∃ y, φ y = algebraMap _ (Localization.AtPrime P) o := by
    have hint : IsIntegral (Localization.AtPrime Q) (o : L) := (o.2).tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff L).mp inferInstance hint
    refine ⟨y, hCL ?_⟩
    rw [hφ', hy, ← IsScalarTower.algebraMap_apply]
    rfl
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y h ↦ hAL (by rw [← hφ', h, hφ']), fun c ↦ ?_⟩
    obtain ⟨⟨o, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    obtain ⟨y, hy⟩ := key o
    obtain ⟨t, ht⟩ := key s
    have hu : IsUnit (φ t) := ht ▸ IsLocalization.map_units _ s
    have := Localization.isLocalHom_localRingHom Q P (Subalgebra.inclusion hA).toRingHom hQ
    have hu' : IsUnit t := isUnit_of_map_unit
      (Localization.localRingHom Q P (Subalgebra.inclusion hA).toRingHom hQ) t hu
    refine ⟨y * hu'.unit⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, map_mul, ← ht, mul_assoc, ← map_mul,
      IsUnit.val_inv_mul, map_one, mul_one, hy]
  exact Algebra.FormallyUnramified.of_equiv (AlgEquiv.ofBijective φ hbij)


open TensorProduct

/-- If `A` is generated by the images of `g₁, g₂` and both `O₁, O₂` are unramified at the
preimages of `Q`, then `A` is unramified at `Q`: near `Q`, `A` is a quotient of a tensor product
of unramified localizations. -/
theorem isUnramifiedAt_of_sup_range {R A O₁ O₂ : Type*} [CommRing R] [CommRing A] [CommRing O₁]
    [CommRing O₂] [Algebra R A] [Algebra R O₁] [Algebra R O₂] [Algebra.EssFiniteType R O₁]
    [Algebra.EssFiniteType R O₂] (g₁ : O₁ →ₐ[R] A) (g₂ : O₂ →ₐ[R] A)
    (hg : g₁.range ⊔ g₂.range = ⊤) (Q : Ideal A) [Q.IsPrime]
    [Algebra.IsUnramifiedAt R (Q.comap g₁)] [Algebra.IsUnramifiedAt R (Q.comap g₂)] :
    Algebra.IsUnramifiedAt R Q := by
  obtain ⟨h₁, hh₁, H₁⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R) (Q.comap g₁)
  obtain ⟨h₂, hh₂, H₂⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R) (Q.comap g₂)
  set g := g₁ h₁ * g₂ h₂ with hg_def
  have hgQ : g ∉ Q := fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim hh₁ hh₂
  let ι : A →ₐ[R] Localization.Away g := IsScalarTower.toAlgHom R A _
  have hu : IsUnit (ι g) := IsLocalization.Away.algebraMap_isUnit g
  have hu₁ : IsUnit ((ι.comp g₁) h₁) := by
    simp only [AlgHom.comp_apply]
    exact isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hu)
  have hu₂ : IsUnit ((ι.comp g₂) h₂) := by
    simp only [AlgHom.comp_apply]
    exact isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hu)
  let Ψ₁ : Localization.Away h₁ →ₐ[R] Localization.Away g := IsLocalization.Away.liftAlgHom h₁ hu₁
  let Ψ₂ : Localization.Away h₂ →ₐ[R] Localization.Away g := IsLocalization.Away.liftAlgHom h₂ hu₂
  let Φ := Algebra.TensorProduct.productMap Ψ₁ Ψ₂
  have hΨ₁ (x : O₁) : Ψ₁ (algebraMap O₁ _ x) = ι (g₁ x) := IsLocalization.Away.lift_eq h₁ hu₁ x
  have hΨ₂ (x : O₂) : Ψ₂ (algebraMap O₂ _ x) = ι (g₂ x) := IsLocalization.Away.lift_eq h₂ hu₂ x
  have hA : ∀ a : A, ι a ∈ Φ.range := by
    have : g₁.range ⊔ g₂.range ≤ Φ.range.comap ι := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨algebraMap O₁ _ x ⊗ₜ 1, by simp [Φ, hΨ₁]⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨1 ⊗ₜ algebraMap O₂ _ x, by simp [Φ, hΨ₂]⟩
    exact fun a ↦ this (hg ▸ Algebra.mem_top)
  let w := Φ (IsLocalization.mk' _ (1 : O₁) ⟨h₁, Submonoid.mem_powers h₁⟩ ⊗ₜ
    IsLocalization.mk' _ (1 : O₂) ⟨h₂, Submonoid.mem_powers h₂⟩)
  have hw : w * ι g = 1 := by
    simp only [w, Φ, Algebra.TensorProduct.productMap_apply_tmul, hg_def, map_mul, ← hΨ₁, ← hΨ₂]
    calc _ = Ψ₁ (IsLocalization.mk' _ (1 : O₁) ⟨h₁, Submonoid.mem_powers h₁⟩ * algebraMap O₁ _ h₁) *
          Ψ₂ (IsLocalization.mk' _ (1 : O₂) ⟨h₂, Submonoid.mem_powers h₂⟩ * algebraMap O₂ _ h₂) := by
            simp only [map_mul]; ring
      _ = 1 := by simp
  have hwmem : w ∈ Φ.range := ⟨_, rfl⟩
  clear_value w
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
    have hz' : z = ι a * w ^ n := by
      calc z = z * (w * ι g) ^ n := by rw [hw, one_pow, mul_one]
        _ = (z * ι (g ^ n)) * w ^ n := by rw [mul_pow, map_pow]; ring
        _ = ι a * w ^ n := by rw [show z * ι (g ^ n) = ι a from hz]
    rw [hz']
    exact Φ.range.mul_mem (hA a) (Φ.range.pow_mem hwmem n)
  have : Algebra.FormallyUnramified (Localization.Away h₁)
      (Localization.Away h₁ ⊗[R] Localization.Away h₂) := inferInstance
  have : Algebra.FormallyUnramified R (Localization.Away h₁ ⊗[R] Localization.Away h₂) :=
    Algebra.FormallyUnramified.comp R (Localization.Away h₁) _
  have : Algebra.FormallyUnramified R (Localization.Away g) :=
    Algebra.FormallyUnramified.of_surjective Φ hsurj
  exact Algebra.basicOpen_subset_unramifiedLocus_iff.mpr this
    (show (⟨Q, inferInstance⟩ : PrimeSpectrum A) ∈ (PrimeSpectrum.basicOpen g : Set _) from hgQ)



/-- Every element of `L₁ ⊔ L₂` has a nonzero `R`-multiple in any `R`-subalgebra containing the
images of the integral closures of `R` in `L₁` and `L₂`. -/
theorem exists_smul_mem_sup [IsDomain R] [IsFractionRing R K]
    (L₁ L₂ : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L₁] [FiniteDimensional K L₂] (A : Subalgebra R ↥(L₁ ⊔ L₂))
    (h₁ : ∀ x : integralClosure R L₁, IntermediateField.inclusion le_sup_left (x : L₁) ∈ A)
    (h₂ : ∀ x : integralClosure R L₂, IntermediateField.inclusion le_sup_right (x : L₂) ∈ A)
    (x : ↥(L₁ ⊔ L₂)) : ∃ r : R, r ≠ 0 ∧ algebraMap R _ r * x ∈ A := by
  let T : Subalgebra K ↥(L₁ ⊔ L₂) :=
    { carrier := {x | ∃ r : R, r ≠ 0 ∧ algebraMap R _ r * x ∈ A}
      mul_mem' := by
        rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
        refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
        rw [map_mul, mul_mul_mul_comm]
        exact A.mul_mem hx hy
      add_mem' := by
        rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
        refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
        have : algebraMap R _ (r * s) * (x + y) =
            algebraMap R _ s * (algebraMap R _ r * x) + algebraMap R _ r * (algebraMap R _ s * y) := by
          rw [map_mul]; ring
        rw [this]
        exact A.add_mem (A.mul_mem (A.algebraMap_mem s) hx) (A.mul_mem (A.algebraMap_mem r) hy)
      algebraMap_mem' := by
        intro k
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hk⟩ := IsLocalization.surj (nonZeroDivisors R) k
        refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
        have : algebraMap R ↥(L₁ ⊔ L₂) b * algebraMap K _ k = algebraMap R _ a := by
          rw [IsScalarTower.algebraMap_apply R K, ← map_mul, mul_comm, hk,
            ← IsScalarTower.algebraMap_apply]
        rw [this]
        exact A.algebraMap_mem a }
  have hT₁ : L₁.toSubalgebra ≤ T.map (L₁ ⊔ L₂).val := by
    intro y hy
    obtain ⟨r, hr, hint⟩ := exists_integral_multiples R K (L := L₁) {⟨y, hy⟩}
    refine ⟨IntermediateField.inclusion le_sup_left ⟨y, hy⟩, ⟨r, hr, ?_⟩, rfl⟩
    have := h₁ ⟨_, hint _ (Finset.mem_singleton_self _)⟩
    convert this using 1
    change _ = IntermediateField.inclusion _ (r • (⟨y, hy⟩ : L₁))
    rw [Algebra.smul_def, map_mul]
    rfl
  have hT₂ : L₂.toSubalgebra ≤ T.map (L₁ ⊔ L₂).val := by
    intro y hy
    obtain ⟨r, hr, hint⟩ := exists_integral_multiples R K (L := L₂) {⟨y, hy⟩}
    refine ⟨IntermediateField.inclusion le_sup_right ⟨y, hy⟩, ⟨r, hr, ?_⟩, rfl⟩
    have := h₂ ⟨_, hint _ (Finset.mem_singleton_self _)⟩
    convert this using 1
    change _ = IntermediateField.inclusion _ (r • (⟨y, hy⟩ : L₂))
    rw [Algebra.smul_def, map_mul]
    rfl
  have hx : (x : AlgebraicClosure K) ∈ (L₁ ⊔ L₂).toSubalgebra := x.2
  rw [IntermediateField.sup_toSubalgebra_of_isAlgebraic_left] at hx
  obtain ⟨y, hy, hyx⟩ := sup_le hT₁ hT₂ hx
  obtain rfl : y = x := Subtype.ext hyx
  exact hy


/-- **Binary composita** (Stacks 0EXR, binary case). Plan: `decompose.md`, "Plan for
`isUnramifiedOutside_iSup`". -/
theorem isUnramifiedOutside_sup [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]
    (L₁ L₂ : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L₁] [FiniteDimensional K L₂] (S : Set (Ideal R))
    (h₁ : IsUnramifiedOutside R (L := L₁) S) (h₂ : IsUnramifiedOutside R (L := L₂) S) :
    IsUnramifiedOutside R (L := ↥(L₁ ⊔ L₂)) S := by
  intro 𝔭 hp h0 hS P hP hlo
  have : Module.Finite R (integralClosure R L₁) :=
    IsIntegralClosure.finite R K L₁ (integralClosure R L₁)
  have : Module.Finite R (integralClosure R L₂) :=
    IsIntegralClosure.finite R K L₂ (integralClosure R L₂)
  have : Module.Finite R (integralClosure R ↥(L₁ ⊔ L₂)) :=
    IsIntegralClosure.finite R K ↥(L₁ ⊔ L₂) (integralClosure R ↥(L₁ ⊔ L₂))
  let f₁ : integralClosure R L₁ →ₐ[R] ↥(L₁ ⊔ L₂) :=
    ((IntermediateField.inclusion le_sup_left).restrictScalars R).comp (integralClosure R L₁).val
  let f₂ : integralClosure R L₂ →ₐ[R] ↥(L₁ ⊔ L₂) :=
    ((IntermediateField.inclusion le_sup_right).restrictScalars R).comp (integralClosure R L₂).val
  let A : Subalgebra R ↥(L₁ ⊔ L₂) := f₁.range ⊔ f₂.range
  have hA : A ≤ integralClosure R ↥(L₁ ⊔ L₂) := sup_le
    (by rintro _ ⟨x, rfl⟩; exact x.2.map ((IntermediateField.inclusion le_sup_left).restrictScalars R))
    (by rintro _ ⟨x, rfl⟩; exact x.2.map ((IntermediateField.inclusion le_sup_right).restrictScalars R))
  have hinj : Function.Injective (algebraMap R ↥(L₁ ⊔ L₂)) := by
    rw [IsScalarTower.algebraMap_eq R K]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective R K)
  have hfrac := exists_smul_mem_sup L₁ L₂ A
    (fun x ↦ Algebra.mem_sup_left ⟨x, rfl⟩) (fun x ↦ Algebra.mem_sup_right ⟨x, rfl⟩)
  have : Module.Finite R A := Module.Finite.of_injective (Subalgebra.inclusion hA).toLinearMap
    (Subalgebra.inclusion_injective hA)
  let g₁ : integralClosure R L₁ →ₐ[R] A := f₁.codRestrict A (fun x ↦ Algebra.mem_sup_left ⟨x, rfl⟩)
  let g₂ : integralClosure R L₂ →ₐ[R] A := f₂.codRestrict A (fun x ↦ Algebra.mem_sup_right ⟨x, rfl⟩)
  have hg : g₁.range ⊔ g₂.range = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [Algebra.map_sup, ← AlgHom.range_comp, ← AlgHom.range_comp, Algebra.map_top,
      Subalgebra.range_val]
    rfl
  let Q := P.comap (Subalgebra.inclusion hA)
  have : Algebra.IsUnramifiedAt R (Q.comap g₁) := h₁ 𝔭 hp h0 hS _ inferInstance inferInstance
  have : Algebra.IsUnramifiedAt R (Q.comap g₂) := h₂ 𝔭 hp h0 hS _ inferInstance inferInstance
  have := isUnramifiedAt_of_sup_range g₁ g₂ hg Q
  exact isUnramifiedAt_of_subalgebra hinj A hA hfrac h0 P Q rfl

end PreimageFields
