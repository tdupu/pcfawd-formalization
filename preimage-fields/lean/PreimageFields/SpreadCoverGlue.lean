/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverOps
public import PreimageFields.GluePushout
public import PreimageFields.GlueIsPullback

/-!
# Gluing two models (Stacks `01ZM`, the gluing step)

Let `Y₀ = A ∪ B` be a `K`-scheme covered by two opens. Given models `𝒜, ℬ` of `A, B` over
`R[1/s]`, models `𝒞_A, 𝒞_B` of `A ∩ B` with open immersions `𝒞_A ↪ 𝒜`, `𝒞_B ↪ ℬ` (bundled in
`GlueSetup`) and an isomorphism `𝒞_A ≅ 𝒞_B` over `R[1/s]` compatible with the generic fibres,
the pushout `𝒜 ⊔_{𝒞_A} ℬ` is a model of `Y₀` (`GlueSetup.glue`).

* `interToRight A B` — the inclusion `A ∩ B ⟶ B`.
* `SpreadModel.opensRange_baseChangeHom` — base change of an open immersion of models.
* `GlueSetup.baseChange` — enlarging `s`.
* `GlueSetup.glue` — the glued model.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

section

variable {Y₀ : Scheme.{u}} (A B : Y₀.Opens)

/-- The inclusion `A ∩ B ⟶ B` (with `A ∩ B` an open of `A`). -/
noncomputable def interToRight : (A.ι ⁻¹ᵁ B).toScheme ⟶ B :=
  IsOpenImmersion.lift B.ι ((A.ι ⁻¹ᵁ B).ι ≫ A.ι) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2)

@[reassoc (attr := simp)]
theorem interToRight_ι : interToRight A B ≫ B.ι = (A.ι ⁻¹ᵁ B).ι ≫ A.ι :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion (interToRight A B) := by
  have : IsOpenImmersion (interToRight A B ≫ B.ι) := by rw [interToRight_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ B.ι

end

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

/-- The base change of an open immersion of models has range the preimage of the range. -/
theorem opensRange_baseChangeHom {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) [IsOpenImmersion F] :
    (baseChangeHom F hF r hsr).opensRange = N.baseChangeFst r hsr ⁻¹ᵁ F.opensRange := by
  have h := isPullback_baseChangeHom F hF r hsr
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨M.baseChangeFst r hsr z, ?_⟩
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  · rintro ⟨w, hw⟩
    let e := h.isoPullback
    obtain ⟨t, ht⟩ : x ∈ Set.range (pullback.snd F (N.baseChangeFst r hsr)) := by
      rw [IsOpenImmersion.range_pullbackSnd]
      exact ⟨w, hw⟩
    refine ⟨e.inv t, ?_⟩
    rw [← ht, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]

theorem preimage_y_baseChange_opensRange {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) [IsOpenImmersion F] :
    (N.baseChange r hsr).y ⁻¹ᵁ (baseChangeHom F hF r hsr).opensRange = N.y ⁻¹ᵁ F.opensRange := by
  rw [opensRange_baseChangeHom, ← Scheme.Hom.comp_preimage, y_baseChangeFst]

end SpreadModel

variable {Y₀ : Scheme.{u}} {q₀ : Y₀ ⟶ Spec (.of K)} (A B : Y₀.Opens)

/-- **Gluing data for two models**: models of `A`, `B` and of `A ∩ B` (twice), with open
immersions of the latter into the former compatible with the generic fibres. -/
structure GlueSetup (q₀ : Y₀ ⟶ Spec (.of K)) (s : R) (hs : s ≠ 0) where
  /-- The model of `A`. -/
  MA : SpreadModel (A.ι ≫ q₀) s hs
  /-- The model of `B`. -/
  MB : SpreadModel (B.ι ≫ q₀) s hs
  /-- A model of `A ∩ B` inside `MA`. -/
  RA : SpreadModel ((A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ q₀) s hs
  /-- A model of `A ∩ B` inside `MB`. -/
  RB : SpreadModel ((A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ q₀) s hs
  /-- `RA ↪ MA`. -/
  iA : RA.obj ⟶ MA.obj
  /-- `RB ↪ MB`. -/
  iB : RB.obj ⟶ MB.obj
  oA : IsOpenImmersion iA
  oB : IsOpenImmersion iB
  hA : iA ≫ MA.p = RA.p
  hB : iB ≫ MB.p = RB.p
  yA : RA.y ≫ iA = (A.ι ⁻¹ᵁ B).ι ≫ MA.y
  yB : RB.y ≫ iB = interToRight A B ≫ MB.y
  preA : MA.y ⁻¹ᵁ iA.opensRange = A.ι ⁻¹ᵁ B
  preB : MB.y ⁻¹ᵁ iB.opensRange = B.ι ⁻¹ᵁ A

attribute [instance] GlueSetup.oA GlueSetup.oB

namespace GlueSetup

variable {A B} {s : R} {hs : s ≠ 0}

/-- Enlarging `s` in gluing data. -/
noncomputable def baseChange (G : GlueSetup A B q₀ s hs) (r : R) (hsr : s * r ≠ 0) :
    GlueSetup A B q₀ (s * r) hsr where
  MA := G.MA.baseChange r hsr
  MB := G.MB.baseChange r hsr
  RA := G.RA.baseChange r hsr
  RB := G.RB.baseChange r hsr
  iA := SpreadModel.baseChangeHom G.iA G.hA r hsr
  iB := SpreadModel.baseChangeHom G.iB G.hB r hsr
  oA := SpreadModel.isOpenImmersion_baseChangeHom _ _ _ _
  oB := SpreadModel.isOpenImmersion_baseChangeHom _ _ _ _
  hA := SpreadModel.baseChangeHom_p _ _ _ _
  hB := SpreadModel.baseChangeHom_p _ _ _ _
  yA := SpreadModel.baseChangeHom_comm _ _ _ _ _ rfl G.yA
  yB := SpreadModel.baseChangeHom_comm _ _ _ _ _ (by rw [interToRight_ι_assoc]) G.yB
  preA := by rw [SpreadModel.preimage_y_baseChange_opensRange, G.preA]
  preB := by rw [SpreadModel.preimage_y_baseChange_opensRange, G.preB]

end GlueSetup

/-- A model `M` of an open `V₀ ⊆ Y₀`, embedded by `j` as an open of `P`, restricts the square of
`y : Y₀ ⟶ P` over `j(M)` to a pullback square, provided `y⁻¹(j(M)) = V₀`. -/
theorem isPullback_restrict_of_model {V₀ : Y₀.Opens} {s : R} {hs : s ≠ 0}
    (M : SpreadModel (V₀.ι ≫ q₀) s hs) {P : Scheme.{u}} (y : Y₀ ⟶ P)
    (p : P ⟶ Spec (.of (awaySubalgebra K s hs))) (j : M.obj ⟶ P) [IsOpenImmersion j]
    (hjp : j ≫ p = M.p) (hy : V₀.ι ≫ y = M.y ≫ j) (hpre : y ⁻¹ᵁ j.opensRange = V₀) :
    IsPullback (y ∣_ j.opensRange) ((y ⁻¹ᵁ j.opensRange).ι ≫ q₀) (j.opensRange.ι ≫ p)
      (awayGeneric K s hs) := by
  refine M.isPullback.of_iso (Y₀.isoOfEq hpre.symm) j.isoOpensRange (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [← cancel_mono j.opensRange.ι, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι,
      Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, hy]
  · rw [Iso.refl_hom, Category.comp_id, Scheme.isoOfEq_hom_ι_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Scheme.Hom.isoOpensRange_hom_ι_assoc, hjp]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]

namespace GlueSetup

variable {A B} {s : R} {hs : s ≠ 0} (G : GlueSetup A B q₀ s hs)

section Glue

variable (e : G.RA.obj ≅ G.RB.obj) (he : e.hom ≫ G.RB.p = G.RA.p) (hey : G.RA.y ≫ e.hom = G.RB.y)

/-- The glued scheme `𝒜 ⊔_{𝒞} ℬ`. -/
noncomputable abbrev gluedObj : Scheme.{u} := pushout G.iA (e.hom ≫ G.iB)

/-- The structure morphism of the glued scheme. -/
noncomputable def gluedP : gluedObj G e ⟶ Spec (.of (awaySubalgebra K s hs)) :=
  pushout.desc G.MA.p G.MB.p (by rw [G.hA, Category.assoc, G.hB, he])

@[reassoc (attr := simp)]
theorem inl_gluedP : pushout.inl _ _ ≫ gluedP G e he = G.MA.p := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_gluedP : pushout.inr _ _ ≫ gluedP G e he = G.MB.p := pushout.inr_desc _ _ _

variable (hAB : A ⊔ B = ⊤)

include hey in
theorem gluedY_comm : (A.ι ⁻¹ᵁ B).ι ≫ G.MA.y ≫ pushout.inl G.iA (e.hom ≫ G.iB) =
    interToRight A B ≫ G.MB.y ≫ pushout.inr G.iA (e.hom ≫ G.iB) :=
  calc (A.ι ⁻¹ᵁ B).ι ≫ G.MA.y ≫ pushout.inl G.iA (e.hom ≫ G.iB)
      = (G.RA.y ≫ G.iA) ≫ pushout.inl G.iA (e.hom ≫ G.iB) := by rw [G.yA, Category.assoc]
    _ = G.RA.y ≫ (e.hom ≫ G.iB) ≫ pushout.inr G.iA (e.hom ≫ G.iB) := by
        rw [Category.assoc, pushout.condition]
    _ = (G.RA.y ≫ e.hom) ≫ G.iB ≫ pushout.inr G.iA (e.hom ≫ G.iB) := by
        simp only [Category.assoc]
    _ = (G.RB.y ≫ G.iB) ≫ pushout.inr G.iA (e.hom ≫ G.iB) := by rw [hey, Category.assoc]
    _ = interToRight A B ≫ G.MB.y ≫ pushout.inr G.iA (e.hom ≫ G.iB) := by
        rw [G.yB, Category.assoc]

/-- The inclusion of the generic fibre `Y₀ ⟶ 𝒜 ⊔_{𝒞} ℬ`. -/
noncomputable def gluedY : Y₀ ⟶ gluedObj G e :=
  (isPushout_opens A B hAB (interToRight A B) (interToRight_ι A B)).desc
    (G.MA.y ≫ pushout.inl _ _) (G.MB.y ≫ pushout.inr _ _) (gluedY_comm G e hey)

theorem ι_gluedY_left : A.ι ≫ gluedY G e hey hAB = G.MA.y ≫ pushout.inl _ _ :=
  IsPushout.inl_desc _ _ _ _

theorem ι_gluedY_right : B.ι ≫ gluedY G e hey hAB = G.MB.y ≫ pushout.inr _ _ :=
  IsPushout.inr_desc _ _ _ _

theorem preimage_gluedY_inl :
    gluedY G e hey hAB ⁻¹ᵁ (pushout.inl G.iA (e.hom ≫ G.iB)).opensRange = A := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ A ⊔ B := hAB ▸ trivial
    rcases hz' with ha | hb
    · exact ha
    · obtain ⟨x, hx⟩ := hz
      have h1 : gluedY G e hey hAB z = pushout.inr G.iA (e.hom ≫ G.iB) (G.MB.y ⟨z, hb⟩) :=
        congrArg (fun φ : B.toScheme ⟶ _ ↦ φ ⟨z, hb⟩) (ι_gluedY_right G e hey hAB)
      rw [h1] at hx
      obtain ⟨w, -, hw⟩ := (pushout_inl_eq_inr_iff _ _ _ _).mp hx
      have hmem : (⟨z, hb⟩ : B.toScheme) ∈ G.MB.y ⁻¹ᵁ G.iB.opensRange :=
        ⟨e.hom w, by rw [← hw]; rfl⟩
      rw [G.preB] at hmem
      exact hmem
  · intro ha
    refine ⟨G.MA.y ⟨z, ha⟩, ?_⟩
    exact (congrArg (fun φ : A.toScheme ⟶ _ ↦ φ ⟨z, ha⟩) (ι_gluedY_left G e hey hAB)).symm

theorem preimage_gluedY_inr :
    gluedY G e hey hAB ⁻¹ᵁ (pushout.inr G.iA (e.hom ≫ G.iB)).opensRange = B := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ A ⊔ B := hAB ▸ trivial
    rcases hz' with ha | hb
    · obtain ⟨x, hx⟩ := hz
      have h1 : gluedY G e hey hAB z = pushout.inl G.iA (e.hom ≫ G.iB) (G.MA.y ⟨z, ha⟩) :=
        congrArg (fun φ : A.toScheme ⟶ _ ↦ φ ⟨z, ha⟩) (ι_gluedY_left G e hey hAB)
      rw [h1] at hx
      obtain ⟨w, hw, -⟩ := (pushout_inl_eq_inr_iff _ _ _ _).mp hx.symm
      have hmem : (⟨z, ha⟩ : A.toScheme) ∈ G.MA.y ⁻¹ᵁ G.iA.opensRange := ⟨w, hw⟩
      rw [G.preA] at hmem
      have : A.ι ⟨z, ha⟩ ∈ B := hmem
      exact this
    · exact hb
  · intro hb
    refine ⟨G.MB.y ⟨z, hb⟩, ?_⟩
    exact (congrArg (fun φ : B.toScheme ⟶ _ ↦ φ ⟨z, hb⟩) (ι_gluedY_right G e hey hAB)).symm

theorem gluedY_p : gluedY G e hey hAB ≫ gluedP G e he = q₀ ≫ awayGeneric K s hs := by
  refine (isPushout_opens A B hAB (interToRight A B) (interToRight_ι A B)).hom_ext ?_ ?_
  · rw [← Category.assoc, ι_gluedY_left, Category.assoc, inl_gluedP, G.MA.isPullback.w,
      Category.assoc]
  · rw [← Category.assoc, ι_gluedY_right, Category.assoc, inr_gluedP, G.MB.isPullback.w,
      Category.assoc]

/-- **The glued model** `𝒜 ⊔_{𝒞} ℬ` of `Y₀ = A ∪ B`. -/
noncomputable def glue : SpreadModel q₀ s hs where
  obj := gluedObj G e
  p := gluedP G e he
  y := gluedY G e hey hAB
  lfp := by
    have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation.{u})
    let V : Bool → (gluedObj G e).Opens := fun b ↦
      cond b (pushout.inl G.iA (e.hom ≫ G.iB)).opensRange
        (pushout.inr G.iA (e.hom ≫ G.iB)).opensRange
    have hV : iSup V = ⊤ := by
      rw [iSup_bool_eq]
      exact opensRange_inl_sup_inr _ _
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
      V hV).mpr fun b ↦ ?_
    cases b
    · change LocallyOfFinitePresentation ((pushout.inr G.iA (e.hom ≫ G.iB)).opensRange.ι ≫ _)
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, inr_gluedP]
      infer_instance
    · change LocallyOfFinitePresentation ((pushout.inl G.iA (e.hom ≫ G.iB)).opensRange.ι ≫ _)
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, inl_gluedP]
      infer_instance
  qc := by
    have := QuasiCompact.compactSpace_of_compactSpace G.MA.p
    have := QuasiCompact.compactSpace_of_compactSpace G.MB.p
    have : CompactSpace (gluedObj G e) := by
      rw [← isCompact_univ_iff]
      have h : (Set.univ : Set (gluedObj G e)) =
          Set.range (pushout.inl G.iA (e.hom ≫ G.iB)) ∪
            Set.range (pushout.inr G.iA (e.hom ≫ G.iB)) := by
        refine (Set.eq_univ_of_forall fun z ↦ ?_).symm
        rcases pushout_inl_or_inr _ _ z with h | h
        · exact Or.inl h
        · exact Or.inr h
      rw [h]
      exact (isCompact_range (pushout.inl G.iA (e.hom ≫ G.iB)).continuous).union
        (isCompact_range (pushout.inr G.iA (e.hom ≫ G.iB)).continuous)
    exact (quasiCompact_iff_compactSpace _).mpr this
  qs := by
    have := quasiSeparatedSpace_of_quasiSeparated G.MA.p
    have := quasiSeparatedSpace_of_quasiSeparated G.MB.p
    have := QuasiCompact.compactSpace_of_compactSpace G.RA.p
    have : IsOpenImmersion (e.hom ≫ G.iB) := inferInstance
    have := quasiSeparatedSpace_pushout G.iA (e.hom ≫ G.iB)
    infer_instance
  isPullback := by
    let V : Bool → (gluedObj G e).Opens := fun b ↦
      cond b (pushout.inl G.iA (e.hom ≫ G.iB)).opensRange
        (pushout.inr G.iA (e.hom ≫ G.iB)).opensRange
    have hV : iSup V = ⊤ := by
      rw [iSup_bool_eq]
      exact opensRange_inl_sup_inr _ _
    refine isPullback_of_iSup_eq_top (gluedY_p G e he hey hAB) V hV fun b ↦ ?_
    cases b
    · exact isPullback_restrict_of_model G.MB _ _ _ (inr_gluedP G e he)
        (ι_gluedY_right G e hey hAB) (preimage_gluedY_inr G e hey hAB)
    · exact isPullback_restrict_of_model G.MA _ _ _ (inl_gluedP G e he)
        (ι_gluedY_left G e hey hAB) (preimage_gluedY_inl G e hey hAB)

end Glue

end GlueSetup

end PreimageFields
