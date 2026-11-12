/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverFinEt

/-!
# Spreading out finite étale morphisms (Stacks `01ZO`, `07RP`), general case

Base change to `R[1/(s r)]` is restriction to the open `p⁻¹(D(r))`
(`SpreadModel.baseChangeHom_iff_morphismRestrict`), so a property of morphisms local on the target
(finite, étale) can be spread out chart by chart: affine charts `V` of the target, made affine
on the source by Stacks `01Z6` (Mathlib's `Scheme.exists_isAffine_of_isLimit`), are handled by
`SpreadModel.exists_isFinite_etale_of_isAffine`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

variable (K) in
/-- `D(r) ⊆ Spec R[1/s]`. -/
noncomputable abbrev awayBasicOpen {s : R} (hs : s ≠ 0) (r : R) :
    (Spec (.of (awaySubalgebra K s hs))).Opens :=
  PrimeSpectrum.basicOpen (algebraMap R (awaySubalgebra K s hs) r)

instance isOpenImmersion_awayIncl {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    IsOpenImmersion (awayIncl K hs r hsr) := by
  let _ : Algebra (awaySubalgebra K s hs) (awaySubalgebra K (s * r) hsr) :=
    (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs r hsr)).toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap R (awaySubalgebra K s hs) r)
      (awaySubalgebra K (s * r) hsr) := isLocalization_awaySubalgebra_mul hs r hsr
  exact IsOpenImmersion.of_isLocalization (algebraMap R (awaySubalgebra K s hs) r)

theorem opensRange_awayIncl {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    (awayIncl K hs r hsr).opensRange = awayBasicOpen K hs r := by
  let _ : Algebra (awaySubalgebra K s hs) (awaySubalgebra K (s * r) hsr) :=
    (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs r hsr)).toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap R (awaySubalgebra K s hs) r)
      (awaySubalgebra K (s * r) hsr) := isLocalization_awaySubalgebra_mul hs r hsr
  exact TopologicalSpace.Opens.ext
    (PrimeSpectrum.localization_away_comap_range (awaySubalgebra K (s * r) hsr) _)

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

/-- **Base change to `R[1/(s r)]` is restriction to `p⁻¹(D(r))`.** -/
theorem baseChangeHom_iff_morphismRestrict (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {M : SpreadModel q s hs} {N : SpreadModel q' s hs} (F : M.obj ⟶ N.obj)
    (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) :
    P (baseChangeHom F hF r hsr) ↔ P (F ∣_ (N.p ⁻¹ᵁ awayBasicOpen K hs r)) := by
  let V := N.p ⁻¹ᵁ awayBasicOpen K hs r
  have hrange : Set.range (N.baseChangeFst r hsr) = Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    change Set.range (pullback.fst N.p (awayIncl K hs r hsr)) = _
    rw [IsOpenImmersion.range_pullbackFst, opensRange_awayIncl]
  have : IsOpenImmersion (N.baseChangeFst r hsr) :=
    inferInstanceAs (IsOpenImmersion (pullback.fst N.p (awayIncl K hs r hsr)))
  let e := IsOpenImmersion.isoOfRangeEq (N.baseChangeFst r hsr) V.ι hrange
  have h := isPullback_baseChangeHom F hF r hsr
  have h' : IsPullback (baseChangeHom F hF r hsr ≫ e.hom) (M.baseChangeFst r hsr) V.ι F := by
    refine h.flip.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [e]
    · simp
  let e' := h'.isoIsPullback _ _ (isPullback_morphismRestrict F V)
  have he' : e'.hom ≫ F ∣_ V = baseChangeHom F hF r hsr ≫ e.hom :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  rw [← MorphismProperty.cancel_right_of_respectsIso P _ e.hom, ← he']
  exact MorphismProperty.cancel_left_of_respectsIso P e'.hom _

/-- Restricting a model morphism over an open `V` of the target. -/
theorem restrict_p {M : SpreadModel q s hs} {N : SpreadModel q' s hs} (F : M.obj ⟶ N.obj)
    (hF : F ≫ N.p = M.p) (V : N.obj.Opens) (hV : IsCompact (V : Set N.obj))
    (hW : IsCompact ((F ⁻¹ᵁ V : M.obj.Opens) : Set M.obj)) :
    F ∣_ V ≫ (N.restrict V hV).p = (M.restrict (F ⁻¹ᵁ V) hW).p := by
  change F ∣_ V ≫ V.ι ≫ N.p = (F ⁻¹ᵁ V).ι ≫ M.p
  rw [morphismRestrict_ι_assoc, hF]

/-- The generic fibre of a restricted model morphism. -/
theorem exists_restrict_generic {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (f : Y ⟶ Z) (hf : f ≫ q' = q) (hFf : M.y ≫ F = f ≫ N.y)
    (V : N.obj.Opens) (hV : IsCompact (V : Set N.obj))
    (hW : IsCompact ((F ⁻¹ᵁ V : M.obj.Opens) : Set M.obj)) :
    ∃ fV : (M.y ⁻¹ᵁ (F ⁻¹ᵁ V)).toScheme ⟶ (N.y ⁻¹ᵁ V).toScheme,
      fV ≫ (N.y ⁻¹ᵁ V).ι ≫ q' = (M.y ⁻¹ᵁ (F ⁻¹ᵁ V)).ι ≫ q ∧
      (M.restrict (F ⁻¹ᵁ V) hW).y ≫ F ∣_ V = fV ≫ (N.restrict V hV).y ∧
      (IsFinite f → IsFinite fV) ∧ (Etale f → Etale fV) := by
  have heq : M.y ⁻¹ᵁ (F ⁻¹ᵁ V) = f ⁻¹ᵁ (N.y ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hFf]
  refine ⟨(Y.isoOfEq heq).hom ≫ f ∣_ (N.y ⁻¹ᵁ V), ?_, ?_, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance⟩
  · rw [Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc, hf]
  · rw [← cancel_mono V.ι]
    change (M.y ∣_ (F ⁻¹ᵁ V) ≫ F ∣_ V) ≫ V.ι = (_ ≫ f ∣_ (N.y ⁻¹ᵁ V)) ≫ N.y ∣_ V ≫ V.ι
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hFf,
      Scheme.isoOfEq_hom_ι_assoc]

/-- An affine base change gives an affine open `p⁻¹(D(r))`. -/
theorem isAffineOpen_preimage_awayBasicOpen (M : SpreadModel q s hs) (r : R) (hsr : s * r ≠ 0)
    (h : IsAffine (M.baseChange r hsr).obj) :
    IsAffineOpen (M.p ⁻¹ᵁ awayBasicOpen K hs r) := by
  have : IsOpenImmersion (M.baseChangeFst r hsr) :=
    inferInstanceAs (IsOpenImmersion (pullback.fst M.p (awayIncl K hs r hsr)))
  have h' := isAffineOpen_opensRange (M.baseChangeFst r hsr)
  have e : (M.baseChangeFst r hsr).opensRange = M.p ⁻¹ᵁ awayBasicOpen K hs r := by
    change (pullback.fst M.p (awayIncl K hs r hsr)).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, opensRange_awayIncl]
  rwa [e] at h'

end SpreadModel

section Restrict

variable {X Y : Scheme.{u}} (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]

theorem morphismRestrict_of_le (F : X ⟶ Y) {V V' : Y.Opens} (h : V' ≤ V) (hP : P (F ∣_ V)) :
    P (F ∣_ V') := by
  have h1 := IsZariskiLocalAtTarget.restrict hP (V.ι ⁻¹ᵁ V')
  rw [P.arrow_mk_iso_iff (morphismRestrictRestrict F V (V.ι ⁻¹ᵁ V'))] at h1
  have e : V.ι ''ᵁ (V.ι ⁻¹ᵁ V') = V' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr h
  rwa [e] at h1

theorem morphismRestrict_of_iSup {ι : Type*} (F : X ⟶ Y) (W : Y.Opens) (V : ι → Y.Opens)
    (hV : iSup V = W) (hP : ∀ i, P (F ∣_ V i)) : P (F ∣_ W) := by
  have hle (i : ι) : V i ≤ W := hV ▸ le_iSup V i
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (fun i ↦ W.ι ⁻¹ᵁ V i) ?_).mpr fun i ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, hV]
    exact W.ι_preimage_self
  · rw [P.arrow_mk_iso_iff (morphismRestrictRestrict F W (W.ι ⁻¹ᵁ V i))]
    have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ V i) = V i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr (hle i)
    rw [e]
    exact hP i

end Restrict

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

theorem quasiCompact_of_model {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) : QuasiCompact F := by
  have : QuasiCompact (F ≫ N.p) := by rw [hF]; infer_instance
  exact MorphismProperty.of_postcomp @QuasiCompact (W' := @QuasiSeparated) F N.p inferInstance this

theorem awayBasicOpen_mul (r r' : R) :
    awayBasicOpen K hs (r * r') = awayBasicOpen K hs r ⊓ awayBasicOpen K hs r' := by
  rw [awayBasicOpen, map_mul, PrimeSpectrum.basicOpen_mul]
  rfl

theorem awayBasicOpen_le_of_dvd {r r' : R} (h : r ∣ r') :
    awayBasicOpen K hs r' ≤ awayBasicOpen K hs r := by
  obtain ⟨c, rfl⟩ := h
  rw [awayBasicOpen_mul]
  exact inf_le_left

set_option backward.isDefEq.respectTransparency.types false in
/-- **Spreading out over one affine chart of the target.** -/
theorem exists_chart {M : SpreadModel q s hs} {N : SpreadModel q' s hs} (F : M.obj ⟶ N.obj)
    (hF : F ≫ N.p = M.p) (f : Y ⟶ Z) (hf : f ≫ q' = q) (hFf : M.y ≫ F = f ≫ N.y)
    [IsFinite f] [Etale f] (V : N.obj.Opens) (hV : IsAffineOpen V) :
    ∃ (r : R) (_ : s * r ≠ 0), IsFinite (F ∣_ (V ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs r)) ∧
      Etale (F ∣_ (V ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs r)) := by
  have := quasiCompact_of_model F hF
  have hVc := hV.isCompact
  have hW : IsCompact ((F ⁻¹ᵁ V : M.obj.Opens) : Set M.obj) :=
    QuasiCompact.isCompact_preimage (f := F) _ V.2 hVc
  let MV := M.restrict (F ⁻¹ᵁ V) hW
  let NV := N.restrict V hVc
  have hFV := restrict_p F hF V hVc hW
  obtain ⟨fV, hfV, hFfV, h1, h2⟩ := exists_restrict_generic F f hf hFf V hVc hW
  have : IsFinite fV := h1 inferInstance
  have : Etale fV := h2 inferInstance
  have : IsAffine NV.obj := hV
  have : IsAffine (N.y ⁻¹ᵁ V).toScheme := by
    obtain ⟨e, -, -⟩ := exists_iso_spec_tensor NV.p NV.y _ NV.isPullback
    exact .of_isIso e.hom
  have hYV : IsAffine (M.y ⁻¹ᵁ (F ⁻¹ᵁ V)).toScheme := isAffine_of_isAffineHom fV
  have : IsAffine MV.cone.pt := hYV
  have : ∀ {i j : (DvdIdx (nonZeroDivisors R))ᵒᵖ} (g : i ⟶ j), IsAffineHom (MV.diagram.map g) :=
    fun g ↦ isAffineHom_diagram_map MV g
  have : ∀ i, CompactSpace (MV.diagram.obj i) := fun i ↦ compactSpace_diagram_obj MV i
  have : ∀ i, QuasiSeparatedSpace (MV.diagram.obj i) := fun i ↦
    quasiSeparatedSpace_diagram_obj MV i
  obtain ⟨i, hi⟩ := Scheme.exists_isAffine_of_isLimit MV.diagram MV.cone MV.isLimitCone
  let ri := i.unop.val
  have hri : s * ri ≠ 0 := mul_ne_zero_of_dvdIdx hs i.unop
  have hWi := MV.isAffineOpen_preimage_awayBasicOpen ri hri hi
  have hVi := NV.isAffineOpen_preimage_awayBasicOpen ri hri
    (inferInstanceAs (IsAffine (pullback NV.p (awayIncl K hs ri hri))))
  let Vi := NV.p ⁻¹ᵁ awayBasicOpen K hs ri
  have hpre : (F ∣_ V) ⁻¹ᵁ Vi = MV.p ⁻¹ᵁ awayBasicOpen K hs ri := by
    rw [← Scheme.Hom.comp_preimage, hFV]
  have hWi' : IsAffineOpen ((F ∣_ V) ⁻¹ᵁ Vi) := by rw [hpre]; exact hWi
  let MVi := MV.restrict ((F ∣_ V) ⁻¹ᵁ Vi) hWi'.isCompact
  let NVi := NV.restrict Vi hVi.isCompact
  have hFVi := restrict_p (M := MV) (N := NV) (F ∣_ V) hFV Vi hVi.isCompact hWi'.isCompact
  obtain ⟨fVi, hfVi, hFfVi, h1', h2'⟩ :=
    exists_restrict_generic (M := MV) (N := NV) (F ∣_ V) fV hfV hFfV Vi hVi.isCompact
      hWi'.isCompact
  have : IsFinite fVi := h1' inferInstance
  have : Etale fVi := h2' inferInstance
  have : IsAffine MVi.obj := hWi'
  have : IsAffine NVi.obj := hVi
  obtain ⟨r, hsr, hfin, het⟩ := exists_isFinite_etale_of_isAffine (M := MVi) (N := NVi)
    (F ∣_ V ∣_ Vi) hFVi fVi hfVi hFfVi
  rw [baseChangeHom_iff_morphismRestrict @IsFinite] at hfin
  rw [baseChangeHom_iff_morphismRestrict @Etale] at het
  have hsir : s * (ri * r) ≠ 0 := by
    rw [← mul_assoc]
    exact mul_ne_zero hri (right_ne_zero_of_mul hsr)
  refine ⟨ri * r, hsir, ?_⟩
  -- the open `V ∩ p⁻¹(D(ri r))` lies in the twice-restricted open
  let X := NVi.p ⁻¹ᵁ awayBasicOpen K hs r
  have hle : V ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs (ri * r) ≤ V.ι ''ᵁ (Vi.ι ''ᵁ X) := by
    rintro z ⟨hzV, hzD⟩
    rw [awayBasicOpen_mul] at hzD
    obtain ⟨hz1, hz2⟩ := hzD
    let v : V.toScheme := ⟨z, hzV⟩
    have hv : v ∈ Vi := hz1
    let w : Vi.toScheme := ⟨v, hv⟩
    have hw : w ∈ X := hz2
    exact ⟨Vi.ι w, ⟨w, hw, rfl⟩, rfl⟩
  have key (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
      (hP : P (F ∣_ V ∣_ Vi ∣_ X)) : P (F ∣_ (V ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs (ri * r))) := by
    rw [P.arrow_mk_iso_iff (morphismRestrictRestrict (F ∣_ V) Vi X),
      P.arrow_mk_iso_iff (morphismRestrictRestrict F V (Vi.ι ''ᵁ X))] at hP
    exact morphismRestrict_of_le P F hle hP
  exact ⟨key @IsFinite hfin, key @Etale het⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **Spreading out finite étale morphisms** (Stacks `01ZO`, `07RP`; EGA IV 8.10.5, 17.7.8).
If a morphism of models `F` over `R[1/s]` restricts to a finite étale morphism `f` of generic
fibres, then its base change to `R[1/(s r)]` is finite étale for some `r` with `s r ≠ 0`.
Proof: cover the target by affine charts `V` (`exists_chart`) and take the product of the `r`. -/
@[stacks 07RP "with `01ZO`, for `Spec K = lim Spec R[1/s]`"]
theorem exists_isFinite_etale' {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (f : Y ⟶ Z) (hf : f ≫ q' = q)
    (hFf : M.y ≫ F = f ≫ N.y) [IsFinite f] [Etale f] :
    ∃ (r : R) (hsr : s * r ≠ 0),
      IsFinite (baseChangeHom F hF r hsr) ∧ Etale (baseChangeHom F hF r hsr) := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace N.p
  obtain ⟨Us, hUs, hUsf, hUstop⟩ := N.obj.isBasis_affineOpens.exists_finite_of_isCompact
    (U := ⊤) isCompact_univ
  have := hUsf.fintype
  choose r hr hfin het using fun V : Us ↦ exists_chart F hF f hf hFf V.1 (hUs V.2)
  let ρ : R := ∏ V : Us, r V
  have hr0 (V : Us) : r V ≠ 0 := right_ne_zero_of_mul (hr V)
  have hρ : s * ρ ≠ 0 := mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr fun V _ ↦ hr0 V)
  have hsup : (⨆ V : Us, (V.1 ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs ρ)) =
      N.p ⁻¹ᵁ awayBasicOpen K hs ρ := by
    rw [← iSup_inf_eq, ← sSup_eq_iSup', ← hUstop, top_inf_eq]
  have key (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] [P.RespectsIso]
      (hP : ∀ V : Us, P (F ∣_ (V.1 ⊓ N.p ⁻¹ᵁ awayBasicOpen K hs (r V)))) :
      P (baseChangeHom F hF ρ hρ) := by
    rw [baseChangeHom_iff_morphismRestrict P]
    refine morphismRestrict_of_iSup P F _ _ hsup fun V ↦ ?_
    refine morphismRestrict_of_le P F (inf_le_inf_left _ (Scheme.Hom.preimage_mono _ ?_)) (hP V)
    exact awayBasicOpen_le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ V))
  exact ⟨ρ, hρ, key @IsFinite hfin, key @Etale het⟩

end SpreadModel

end PreimageFields
