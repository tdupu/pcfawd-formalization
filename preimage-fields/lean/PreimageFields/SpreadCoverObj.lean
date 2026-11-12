/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverGlue
public import PreimageFields.SpreadCoverAffine

/-!
# Spreading out a scheme (Stacks `01ZM`, the object part)

* `GlueSetup.exists_of_models` — models of `A` and `B` give gluing data over some `R[1/s]`:
  `A ∩ B` is descended to quasi-compact opens of both models (Stacks `01Z4`, Mathlib's
  `exists_preimage_eq`).
* `GlueSetup.exists_iso` — after enlarging `s`, the two models of `A ∩ B` become isomorphic
  (Stacks `01ZC`, `SpreadModel.exists_hom` and `SpreadModel.exists_baseChangeHom_eq`).
* `exists_spreadModel_sup` — models of `A`, `B` give a model of `A ∪ B`.
* `exists_spreadModel'` — a quasi-compact `K`-scheme locally of finite type has a model, by
  induction on a finite affine open cover.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

namespace SpreadModel

variable {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {s : R} {hs : s ≠ 0}

/-- Transport of a model along an isomorphism `Y' ≅ Y` (with a prescribed structure map). -/
noncomputable def ofIsoEq (M : SpreadModel q s hs) {Y' : Scheme.{u}} (e : Y' ≅ Y)
    (q₂ : Y' ⟶ Spec (.of K)) (hq : e.hom ≫ q = q₂) : SpreadModel q₂ s hs where
  obj := M.obj
  p := M.p
  y := e.hom ≫ M.y
  lfp := inferInstance
  qc := inferInstance
  qs := inferInstance
  isPullback := by
    subst hq
    exact (M.ofIso e).isPullback

end SpreadModel

variable {Y₀ : Scheme.{u}} {q₀ : Y₀ ⟶ Spec (.of K)} {A B : Y₀.Opens}

theorem range_interToRight :
    Set.range (interToRight A B) = Set.range (B.ι ⁻¹ᵁ A).ι := by
  rw [Scheme.Opens.range_ι]
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    change B.ι (interToRight A B c) ∈ A
    rw [← Scheme.Hom.comp_apply, interToRight_ι, Scheme.Hom.comp_apply]
    exact ((A.ι ⁻¹ᵁ B).ι c).2
  · intro hx
    have hA : B.ι x ∈ A := hx
    refine ⟨⟨⟨B.ι x, hA⟩, ?_⟩, ?_⟩
    · change B.ι x ∈ B
      exact x.2
    · apply B.ι.isOpenEmbedding.injective
      exact (congrArg (fun φ : (A.ι ⁻¹ᵁ B).toScheme ⟶ Y₀ ↦ φ ⟨⟨B.ι x, hA⟩, x.2⟩)
        (interToRight_ι A B)).trans rfl

namespace GlueSetup

/-- **Gluing data from two models** (Stacks `01Z4`): the open `A ∩ B` descends to
quasi-compact opens of both models over some `R[1/(s k)]`. -/
theorem exists_of_models {s : R} {hs : s ≠ 0} (MA : SpreadModel (A.ι ≫ q₀) s hs)
    (MB : SpreadModel (B.ι ≫ q₀) s hs) (hcA : IsCompact ((A.ι ⁻¹ᵁ B : A.toScheme.Opens) :
      Set A.toScheme)) (hcB : IsCompact ((B.ι ⁻¹ᵁ A : B.toScheme.Opens) : Set B.toScheme)) :
    ∃ (k : R) (hsk : s * k ≠ 0), Nonempty (GlueSetup A B q₀ (s * k) hsk) := by
  obtain ⟨i, VA, hVA, hpA⟩ := exists_preimage_eq MA.diagram MA.cone MA.isLimitCone _ hcA
  obtain ⟨j, VB, hVB, hpB⟩ := exists_preimage_eq MB.diagram MB.cone MB.isLimitCone _ hcB
  let k : (DvdIdx (nonZeroDivisors R))ᵒᵖ :=
    Opposite.op ⟨i.unop.val * j.unop.val, mul_mem i.unop.mem j.unop.mem⟩
  let fi : k ⟶ i := (homOfLE (dvd_mul_right i.unop.val j.unop.val)).op
  let fj : k ⟶ j := (homOfLE (dvd_mul_left j.unop.val i.unop.val)).op
  let WA := MA.diagram.map fi ⁻¹ᵁ VA
  let WB := MB.diagram.map fj ⁻¹ᵁ VB
  have hWA : IsCompact (WA : Set (MA.diagram.obj k)) :=
    QuasiCompact.isCompact_preimage _ VA.2 hVA
  have hWB : IsCompact (WB : Set (MB.diagram.obj k)) :=
    QuasiCompact.isCompact_preimage _ VB.2 hVB
  have hsk := mul_ne_zero_of_dvdIdx hs k.unop
  let MA' := MA.baseChange k.unop.val hsk
  let MB' := MB.baseChange k.unop.val hsk
  have hpA' : MA'.y ⁻¹ᵁ WA = A.ι ⁻¹ᵁ B := by
    rw [← hpA, ← Scheme.Hom.comp_preimage]
    exact congrArg (· ⁻¹ᵁ VA) (MA.cone.w fi)
  have hpB' : MB'.y ⁻¹ᵁ WB = B.ι ⁻¹ᵁ A := by
    rw [← hpB, ← Scheme.Hom.comp_preimage]
    exact congrArg (· ⁻¹ᵁ VB) (MB.cone.w fj)
  -- the two models of `A ∩ B`
  let eA : (A.ι ⁻¹ᵁ B).toScheme ≅ (MA'.y ⁻¹ᵁ WA).toScheme := A.toScheme.isoOfEq hpA'.symm
  let eB : (A.ι ⁻¹ᵁ B).toScheme ≅ (MB'.y ⁻¹ᵁ WB).toScheme :=
    IsOpenImmersion.isoOfRangeEq (interToRight A B) (B.ι ⁻¹ᵁ A).ι range_interToRight ≪≫
      B.toScheme.isoOfEq hpB'.symm
  have heB : eB.hom ≫ (MB'.y ⁻¹ᵁ WB).ι = interToRight A B := by
    simp only [eB, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  let RA := (MA'.restrict WA hWA).ofIsoEq eA ((A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ q₀) (by
    simp only [eA, Scheme.isoOfEq_hom_ι_assoc])
  let RB := (MB'.restrict WB hWB).ofIsoEq eB ((A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ q₀) (by
    rw [reassoc_of% heB, interToRight_ι_assoc])
  refine ⟨k.unop.val, hsk, ⟨
    { MA := MA'
      MB := MB'
      RA := RA
      RB := RB
      iA := WA.ι
      iB := WB.ι
      oA := show IsOpenImmersion (Scheme.Opens.ι WA) from inferInstance
      oB := show IsOpenImmersion (Scheme.Opens.ι WB) from inferInstance
      hA := rfl
      hB := rfl
      yA := ?_
      yB := ?_
      preA := by erw [Scheme.Opens.opensRange_ι]; exact hpA'
      preB := by erw [Scheme.Opens.opensRange_ι]; exact hpB' }⟩⟩
  · change (eA.hom ≫ MA'.y ∣_ WA) ≫ WA.ι = _
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  · change (eB.hom ≫ MB'.y ∣_ WB) ≫ WB.ι = _
    rw [Category.assoc, morphismRestrict_ι, reassoc_of% heB]

/-- **The two models of `A ∩ B` become isomorphic after enlarging `s`** (Stacks `01ZC`). -/
theorem exists_iso {s : R} {hs : s ≠ 0} (G : GlueSetup A B q₀ s hs) :
    ∃ (s' : R) (hs' : s' ≠ 0) (G' : GlueSetup A B q₀ s' hs') (e : G'.RA.obj ≅ G'.RB.obj),
      e.hom ≫ G'.RB.p = G'.RA.p ∧ G'.RA.y ≫ e.hom = G'.RB.y := by
  obtain ⟨r1, h1, F, hFp, hFy⟩ := SpreadModel.exists_hom G.RA G.RB (𝟙 _) (Category.id_comp _)
  let G1 := G.baseChange r1 h1
  obtain ⟨r2, h2, Gm, hGp, hGy⟩ :=
    SpreadModel.exists_hom G1.RB G1.RA (𝟙 _) (Category.id_comp _)
  let G2 := G1.baseChange r2 h2
  let F2 := SpreadModel.baseChangeHom F hFp r2 h2
  have hF2p : F2 ≫ G2.RB.p = G2.RA.p := SpreadModel.baseChangeHom_p F hFp r2 h2
  have hF2y : G2.RA.y ≫ F2 = G2.RB.y :=
    (SpreadModel.baseChangeHom_comm F hFp r2 h2 (𝟙 _) (Category.id_comp _) hFy).trans
      (Category.id_comp _)
  have hGp' : Gm ≫ G2.RA.p = G2.RB.p := hGp
  have hGy' : G2.RB.y ≫ Gm = G2.RA.y := hGy.trans (Category.id_comp _)
  obtain ⟨r3, h3, hc1⟩ := SpreadModel.exists_baseChangeHom_eq (F2 ≫ Gm) (𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (F2 ≫ ·) hGp').trans hF2p)) (Category.id_comp _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Gm) hF2y).trans
      (hGy'.trans (Category.comp_id _).symm)))
  let G3 := G2.baseChange r3 h3
  let F3 := SpreadModel.baseChangeHom F2 hF2p r3 h3
  let Gm3 := SpreadModel.baseChangeHom Gm hGp' r3 h3
  have hF3p : F3 ≫ G3.RB.p = G3.RA.p := SpreadModel.baseChangeHom_p F2 hF2p r3 h3
  have hGm3p : Gm3 ≫ G3.RA.p = G3.RB.p := SpreadModel.baseChangeHom_p Gm hGp' r3 h3
  have hF3y : G3.RA.y ≫ F3 = G3.RB.y :=
    (SpreadModel.baseChangeHom_comm F2 hF2p r3 h3 (𝟙 _) (Category.id_comp _)
      (hF2y.trans (Category.id_comp _).symm)).trans (Category.id_comp _)
  have hGm3y : G3.RB.y ≫ Gm3 = G3.RA.y :=
    (SpreadModel.baseChangeHom_comm Gm hGp' r3 h3 (𝟙 _) (Category.id_comp _)
      (hGy'.trans (Category.id_comp _).symm)).trans (Category.id_comp _)
  have hFG3 : F3 ≫ Gm3 = 𝟙 _ :=
    (SpreadModel.baseChangeHom_comp F2 hF2p Gm hGp' r3 h3).symm.trans
      (hc1.trans (SpreadModel.baseChangeHom_id _ r3 h3))
  obtain ⟨r4, h4, hc2⟩ := SpreadModel.exists_baseChangeHom_eq (Gm3 ≫ F3) (𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (Gm3 ≫ ·) hF3p).trans hGm3p)) (Category.id_comp _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F3) hGm3y).trans
      (hF3y.trans (Category.comp_id _).symm)))
  let G4 := G3.baseChange r4 h4
  let F4 := SpreadModel.baseChangeHom F3 hF3p r4 h4
  let Gm4 := SpreadModel.baseChangeHom Gm3 hGm3p r4 h4
  refine ⟨_, h4, G4, ⟨F4, Gm4, ?_, ?_⟩, SpreadModel.baseChangeHom_p F3 hF3p r4 h4, ?_⟩
  · refine (SpreadModel.baseChangeHom_comp F3 hF3p Gm3 hGm3p r4 h4).symm.trans ?_
    refine Eq.trans ?_ (SpreadModel.baseChangeHom_id _ r4 h4)
    congr 1
  · exact (SpreadModel.baseChangeHom_comp Gm3 hGm3p F3 hF3p r4 h4).symm.trans
      (hc2.trans (SpreadModel.baseChangeHom_id _ r4 h4))
  · exact (SpreadModel.baseChangeHom_comm F3 hF3p r4 h4 (𝟙 _) (Category.id_comp _)
      (hF3y.trans (Category.id_comp _).symm)).trans (Category.id_comp _)

end GlueSetup

/-- **Models of `A` and `B` give a model of `A ∪ B`** (Stacks `01ZM`, gluing step). -/
theorem exists_spreadModel_sup {s : R} {hs : s ≠ 0} (hAB : A ⊔ B = ⊤)
    (MA : SpreadModel (A.ι ≫ q₀) s hs) (MB : SpreadModel (B.ι ≫ q₀) s hs)
    (hcA : IsCompact ((A.ι ⁻¹ᵁ B : A.toScheme.Opens) : Set A.toScheme))
    (hcB : IsCompact ((B.ι ⁻¹ᵁ A : B.toScheme.Opens) : Set B.toScheme)) :
    ∃ (s' : R) (hs' : s' ≠ 0), Nonempty (SpreadModel q₀ s' hs') := by
  obtain ⟨k, hk, ⟨G⟩⟩ := GlueSetup.exists_of_models MA MB hcA hcB
  obtain ⟨s', hs', G', e, he, hey⟩ := G.exists_iso
  exact ⟨s', hs', ⟨G'.glue e he hey hAB⟩⟩

theorem isCompact_of_isOpenImmersion {Y Z : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    (f : Z ⟶ Y) [IsOpenImmersion f] (S : Set Z) : IsCompact S :=
  f.isOpenEmbedding.isInducing.isCompact_iff.mpr (TopologicalSpace.NoetherianSpace.isCompact _)

variable (R) in
/-- **Spreading out a scheme** (Stacks `01ZM`, object part): a quasi-compact `K`-scheme locally of
finite type has a model over some `R[1/s]`. Induction on a finite affine open cover, gluing one
affine model at a time (`exists_spreadModel_sup`). -/
theorem exists_spreadModel' {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) [QuasiCompact q]
    [LocallyOfFiniteType q] : ∃ (s : R) (hs : s ≠ 0), Nonempty (SpreadModel q s hs) := by
  classical
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian Y := ⟨⟩
  have key : ∀ S : Finset Y.Opens, (∀ U ∈ S, IsAffineOpen U) →
      ∃ (s : R) (hs : s ≠ 0), Nonempty (SpreadModel ((S.sup id).ι ≫ q) s hs) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have : IsAffine ((Finset.sup ∅ id : Y.Opens).toScheme) := isAffineOpen_bot Y
      exact exists_spreadModel_of_isAffine R _
    | insert a S ha ih =>
      intro hS
      obtain ⟨s₁, hs₁, ⟨M'⟩⟩ := ih fun U hU ↦ hS U (Finset.mem_insert_of_mem hU)
      have : IsAffine a.toScheme := hS a (Finset.mem_insert_self a S)
      obtain ⟨s₂, hs₂, ⟨MW⟩⟩ := exists_spreadModel_of_isAffine R (a.ι ≫ q)
      set V' := S.sup id
      set V := (insert a S).sup id with hVdef
      have hV : V = a ⊔ V' := Finset.sup_insert
      have haV : a ≤ V := hV ▸ le_sup_left
      have hV'V : V' ≤ V := hV ▸ le_sup_right
      let A : V.toScheme.Opens := V.ι ⁻¹ᵁ a
      let B : V.toScheme.Opens := V.ι ⁻¹ᵁ V'
      have hAB : A ⊔ B = ⊤ := by
        refine top_le_iff.mp fun z _ ↦ ?_
        have hz : V.ι z ∈ a ⊔ V' := hV ▸ z.2
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hrA : Set.range (A.ι ≫ V.ι) = Set.range a.ι := by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
          Scheme.Opens.range_ι]
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hx
          exact ⟨⟨x, haV hx⟩, hx, rfl⟩
      have hrB : Set.range (B.ι ≫ V.ι) = Set.range V'.ι := by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
          Scheme.Opens.range_ι]
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hx
          exact ⟨⟨x, hV'V hx⟩, hx, rfl⟩
      let eA := IsOpenImmersion.isoOfRangeEq (A.ι ≫ V.ι) a.ι hrA
      let eB := IsOpenImmersion.isoOfRangeEq (B.ι ≫ V.ι) V'.ι hrB
      have h12 : s₂ * s₁ ≠ 0 := mul_ne_zero hs₂ hs₁
      let MA := (MW.baseChange s₁ h12).ofIsoEq eA (A.ι ≫ V.ι ≫ q) (by
        rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Category.assoc])
      let MB := ((M'.baseChange s₂ (mul_ne_zero hs₁ hs₂)).cast h12 (mul_comm _ _)).ofIsoEq eB
        (B.ι ≫ V.ι ≫ q) (by rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Category.assoc])
      have : TopologicalSpace.NoetherianSpace Y := inferInstance
      exact exists_spreadModel_sup hAB MA MB (isCompact_of_isOpenImmersion (A.ι ≫ V.ι) _)
        (isCompact_of_isOpenImmersion (B.ι ≫ V.ι) _)
  obtain ⟨Us, hUs, hUsf, hUstop⟩ := Y.isBasis_affineOpens.exists_finite_of_isCompact
    (U := ⊤) isCompact_univ
  have hsup : hUsf.toFinset.sup id = ⊤ := by
    rw [Finset.sup_id_eq_sSup, Set.Finite.coe_toFinset, ← hUstop]
  obtain ⟨s, hs, ⟨M⟩⟩ := key hUsf.toFinset fun U hU ↦ hUs ((Set.Finite.mem_toFinset _).mp hU)
  let W : Y.Opens := hUsf.toFinset.sup id
  have hr : Set.range (𝟙 Y) = Set.range (Scheme.Opens.ι W) := by
    rw [Scheme.Opens.range_ι]
    change _ = ((hUsf.toFinset.sup id : Y.Opens) : Set Y)
    rw [hsup]
    simp
  let e := IsOpenImmersion.isoOfRangeEq (𝟙 Y) (Scheme.Opens.ι W) hr
  exact ⟨s, hs, ⟨M.ofIsoEq e q (by
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Category.id_comp])⟩⟩

end PreimageFields
