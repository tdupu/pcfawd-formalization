/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Pushouts of open immersions of schemes

Mathlib constructs the pushout of two open immersions `f : U ⟶ X`, `g : U ⟶ Y` as a locally
directed colimit. Here:

* `pushout_inl_eq_inr_iff` — `inl x = inr y` iff `x = f w` and `y = g w` for some `w`.
* `pushout_inl_or_inr` — every point comes from `X` or `Y`.
* `isPushout_opens` — a scheme covered by two opens `A, B` is the pushout of
  `A ⊇ A ∩ B ⊆ B`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

theorem pushout_inl_eq_inr_iff (x : X) (y : Y) :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ w : U, f w = x ∧ g w = y := by
  constructor
  · intro h
    obtain ⟨k, fi, fj, w, hi, hj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g) (i := WalkingSpan.left)
        (j := WalkingSpan.right)).mp h
    rcases k with _ | ⟨_ | _⟩
    · cases fi
      cases fj
      exact ⟨w, hi, hj⟩
    · cases fj
    · cases fi
  · rintro ⟨w, rfl, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

theorem pushout_inl_or_inr (z : (pushout f g : Scheme.{u})) :
    (∃ x, pushout.inl f g x = z) ∨ ∃ y, pushout.inr f g y = z := by
  obtain ⟨k, xk, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) z
  rcases k with _ | ⟨_ | _⟩
  · left
    refine ⟨f xk, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun h ↦ h.base xk) (colimit.w (span f g) (WidePushoutShape.Hom.init
      WalkingPair.left))
  · exact Or.inl ⟨xk, rfl⟩
  · exact Or.inr ⟨xk, rfl⟩

theorem opensRange_inl_sup_inr :
    (pushout.inl f g).opensRange ⊔ (pushout.inr f g).opensRange = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  rcases pushout_inl_or_inr f g z with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨y, hy⟩

omit [IsOpenImmersion f] [IsOpenImmersion g] in
theorem inl_image_inter_inr_image [IsOpenImmersion f] [IsOpenImmersion g] (a : Set X)
    (b : Set Y) :
    pushout.inl f g '' a ∩ pushout.inr f g '' b = pushout.inl f g '' (a ∩ f '' (g ⁻¹' b)) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    obtain ⟨w, rfl, rfl⟩ := (pushout_inl_eq_inr_iff f g x y).mp hxy.symm
    exact ⟨f w, ⟨hx, w, hy, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hx, w, hw, rfl⟩, rfl⟩
    exact ⟨⟨f w, hx, rfl⟩, ⟨g w, hw, ((pushout_inl_eq_inr_iff f g _ _).mpr ⟨w, rfl, rfl⟩).symm⟩⟩

/-- **A pushout of two quasi-separated schemes along a quasi-compact open is
quasi-separated.** -/
theorem quasiSeparatedSpace_pushout [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [CompactSpace U] : QuasiSeparatedSpace (pushout f g : Scheme.{u}) := by
  let V : X.affineOpens ⊕ Y.affineOpens → (pushout f g : Scheme.{u}).Opens :=
    Sum.elim (fun a ↦ pushout.inl f g ''ᵁ a.1) (fun b ↦ pushout.inr f g ''ᵁ b.1)
  have hcpt (y : Y.affineOpens) : IsCompact (f '' (g ⁻¹' (y.1 : Set Y))) := by
    refine IsCompact.image ?_ f.continuous
    have h1 : g ⁻¹' (y.1 : Set Y) = g ⁻¹' ((y.1 : Set Y) ∩ Set.range g) := by
      rw [Set.preimage_inter, Set.preimage_range, Set.inter_univ]
    rw [h1]
    refine g.isOpenEmbedding.isInducing.isCompact_preimage' ?_ Set.inter_subset_right
    exact QuasiSeparatedSpace.inter_isCompact _ _ y.1.2 y.2.isCompact
      g.isOpenEmbedding.isOpen_range (isCompact_range g.continuous)
  have hopen (y : Y.affineOpens) : IsOpen (f '' (g ⁻¹' (y.1 : Set Y))) :=
    f.isOpenEmbedding.isOpenMap _ (y.1.2.preimage g.continuous)
  refine Scheme.quasiSeparatedSpace_of_isOpenCover V ?_ ?_ ?_
  · refine top_le_iff.mp fun z _ ↦ ?_
    rcases pushout_inl_or_inr f g z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨a, ha⟩ : ∃ a : X.affineOpens, x ∈ (a : X.Opens) := by
        have : x ∈ ⨆ i : X.affineOpens, (i : X.Opens) := by
          rw [iSup_affineOpens_eq_top]; trivial
        simpa using this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inl a, x, ha, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : Y.affineOpens, y ∈ (b : Y.Opens) := by
        have : y ∈ ⨆ i : Y.affineOpens, (i : Y.Opens) := by
          rw [iSup_affineOpens_eq_top]; trivial
        simpa using this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inr b, y, hb, rfl⟩
  · rintro (a | b)
    · exact a.2.image_of_isOpenImmersion _
    · exact b.2.image_of_isOpenImmersion _
  · rintro (a | b) (a' | b')
    · change IsCompact (pushout.inl f g '' a.1 ∩ pushout.inl f g '' a'.1)
      rw [← Set.image_inter (pushout.inl f g).isOpenEmbedding.injective]
      exact (QuasiSeparatedSpace.inter_isCompact _ _ a.1.2 a.2.isCompact a'.1.2
        a'.2.isCompact).image (pushout.inl f g).continuous
    · change IsCompact (pushout.inl f g '' a.1 ∩ pushout.inr f g '' b'.1)
      rw [inl_image_inter_inr_image]
      exact (QuasiSeparatedSpace.inter_isCompact _ _ a.1.2 a.2.isCompact (hopen b')
        (hcpt b')).image (pushout.inl f g).continuous
    · change IsCompact (pushout.inr f g '' b.1 ∩ pushout.inl f g '' a'.1)
      rw [Set.inter_comm, inl_image_inter_inr_image]
      exact (QuasiSeparatedSpace.inter_isCompact _ _ a'.1.2 a'.2.isCompact (hopen b)
        (hcpt b)).image (pushout.inl f g).continuous
    · change IsCompact (pushout.inr f g '' b.1 ∩ pushout.inr f g '' b'.1)
      rw [← Set.image_inter (pushout.inr f g).isOpenEmbedding.injective]
      exact (QuasiSeparatedSpace.inter_isCompact _ _ b.1.2 b.2.isCompact b'.1.2
        b'.2.isCompact).image (pushout.inr f g).continuous

/-- **A scheme covered by two opens is their pushout** along the intersection. -/
theorem isPushout_opens {Z : Scheme.{u}} (A B : Z.Opens) (hAB : A ⊔ B = ⊤)
    (j : (A.ι ⁻¹ᵁ B).toScheme ⟶ B) [IsOpenImmersion j]
    (hj : j ≫ B.ι = (A.ι ⁻¹ᵁ B).ι ≫ A.ι) :
    IsPushout (A.ι ⁻¹ᵁ B).ι j A.ι B.ι := by
  let k := pushout.desc A.ι B.ι hj.symm
  have hl : pushout.inl _ _ ≫ k = A.ι := pushout.inl_desc _ _ _
  have hr : pushout.inr _ _ ≫ k = B.ι := pushout.inr_desc _ _ _
  have hinj : Function.Injective k := by
    intro z₁ z₂ h
    have el (a : A.toScheme) : k (pushout.inl (A.ι ⁻¹ᵁ B).ι j a) = A.ι a :=
      congrArg (fun φ : A.toScheme ⟶ Z ↦ φ a) hl
    have er (b : B.toScheme) : k (pushout.inr (A.ι ⁻¹ᵁ B).ι j b) = B.ι b :=
      congrArg (fun φ : B.toScheme ⟶ Z ↦ φ b) hr
    have key (a : A.toScheme) (b : B.toScheme)
        (hab : k (pushout.inl (A.ι ⁻¹ᵁ B).ι j a) = k (pushout.inr (A.ι ⁻¹ᵁ B).ι j b)) :
        pushout.inl (A.ι ⁻¹ᵁ B).ι j a = pushout.inr (A.ι ⁻¹ᵁ B).ι j b := by
      rw [el, er] at hab
      have ha : a ∈ A.ι ⁻¹ᵁ B := by
        change A.ι a ∈ B
        rw [hab]
        exact b.2
      obtain ⟨c, hc⟩ : ∃ c, (A.ι ⁻¹ᵁ B).ι c = a := ⟨⟨a, ha⟩, rfl⟩
      refine (pushout_inl_eq_inr_iff _ _ _ _).mpr ⟨c, hc, B.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply, hc, hab]
    rcases pushout_inl_or_inr (A.ι ⁻¹ᵁ B).ι j z₁ with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases pushout_inl_or_inr (A.ι ⁻¹ᵁ B).ι j z₂ with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [el, el] at h
      rw [A.ι.isOpenEmbedding.injective h]
    · exact key a b' h
    · exact (key a' b h.symm).symm
    · rw [er, er] at h
      rw [B.ι.isOpenEmbedding.injective h]
  have : IsOpenImmersion k := by
    refine IsOpenImmersion.of_openCover_source k
      (Scheme.IsLocallyDirected.openCover (span (A.ι ⁻¹ᵁ B).ι j)) hinj fun i ↦ ?_
    rcases i with _ | ⟨_ | _⟩
    · change IsOpenImmersion (colimit.ι (span (A.ι ⁻¹ᵁ B).ι j) WalkingSpan.zero ≫ k)
      rw [← colimit.w (span (A.ι ⁻¹ᵁ B).ι j) (WidePushoutShape.Hom.init WalkingPair.left),
        Category.assoc]
      change IsOpenImmersion ((A.ι ⁻¹ᵁ B).ι ≫ pushout.inl _ _ ≫ k)
      rw [hl]
      infer_instance
    · change IsOpenImmersion (pushout.inl _ _ ≫ k)
      rw [hl]
      infer_instance
    · change IsOpenImmersion (pushout.inr _ _ ≫ k)
      rw [hr]
      infer_instance
  have : IsIso k := by
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top k (top_le_iff.mp fun z _ ↦ ?_)
    have hz : z ∈ A ⊔ B := hAB ▸ trivial
    rcases hz with hz | hz
    · refine ⟨pushout.inl (A.ι ⁻¹ᵁ B).ι j ⟨z, hz⟩, ?_⟩
      exact congrArg (fun φ : A.toScheme ⟶ Z ↦ φ ⟨z, hz⟩) hl
    · refine ⟨pushout.inr (A.ι ⁻¹ᵁ B).ι j ⟨z, hz⟩, ?_⟩
      exact congrArg (fun φ : B.toScheme ⟶ Z ↦ φ ⟨z, hz⟩) hr
  exact IsPushout.of_iso_pushout ⟨hj.symm⟩ (asIso k).symm
    (by rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, hl])
    (by rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, hr])

end AlgebraicGeometry
