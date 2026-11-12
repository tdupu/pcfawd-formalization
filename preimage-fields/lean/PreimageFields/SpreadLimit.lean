/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Spreading out a morphism from `Spec` of a localization (Stacks `01ZC`)

For a localization `L = M⁻¹B`, `Spec L` is the cofiltered limit of the affine schemes
`Spec B[1/m]`, `m ∈ M` (ordered by divisibility). By Mathlib's `01ZC`
(`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`), every `S`-morphism
`Spec L ⟶ 𝒰` to a scheme `𝒰` locally of finite presentation over `S` factors through
some `Spec B[1/m]`.

* `DvdIdx M` — the elements of `M`, preordered by divisibility (a directed preorder).
* `awayDiagram M` — `m ↦ B[1/m]`, and `awayCocone M L` — the maps `B[1/m] → L`.
* `isColimitAwayCocone` — `L = colim B[1/m]`.
* `exists_away_lift` — the factorization (Stacks `01ZC`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

/-- The elements of a submonoid, preordered by divisibility. -/
structure DvdIdx {B : Type u} [CommMonoid B] (M : Submonoid B) : Type u where
  /-- The underlying element. -/
  val : B
  mem : val ∈ M

namespace DvdIdx

variable {B : Type u} [CommMonoid B] (M : Submonoid B)

instance : Preorder (DvdIdx M) where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : IsDirected (DvdIdx M) (· ≤ ·) :=
  ⟨fun a b ↦ ⟨⟨a.val * b.val, M.mul_mem a.mem b.mem⟩, dvd_mul_right a.val _,
    dvd_mul_left b.val _⟩⟩

/-- `1` as an index. -/
def one : DvdIdx M := ⟨1, M.one_mem⟩

instance : Nonempty (DvdIdx M) := ⟨one M⟩

theorem one_le (m : DvdIdx M) : one M ≤ m := one_dvd m.val

end DvdIdx

section Away

variable {B : Type u} [CommRing B] (M : Submonoid B)

/-- The transition map `B[1/m] → B[1/m']` for `m ∣ m'`. -/
noncomputable def awayTransition {m m' : B} (h : m ∣ m') :
    Localization.Away m →+* Localization.Away m' :=
  IsLocalization.Away.lift m (g := algebraMap B (Localization.Away m'))
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit m'))

@[simp]
theorem awayTransition_algebraMap {m m' : B} (h : m ∣ m') (b : B) :
    awayTransition h (algebraMap B _ b) = algebraMap B _ b :=
  IsLocalization.Away.lift_eq _ _ _

theorem awayTransition_comp {m m' : B} (h : m ∣ m') :
    (awayTransition h).comp (algebraMap B (Localization.Away m)) =
      algebraMap B (Localization.Away m') :=
  RingHom.ext (awayTransition_algebraMap h)

/-- The diagram `m ↦ B[1/m]` over `DvdIdx M`. -/
noncomputable def awayDiagram : DvdIdx M ⥤ CommRingCat.{u} where
  obj m := .of (Localization.Away m.val)
  map {m m'} h := CommRingCat.ofHom (awayTransition (leOfHom h))
  map_id m := by
    ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers m.val) (RingHom.ext fun b ↦ ?_)
    exact awayTransition_algebraMap (dvd_refl m.val) b
  map_comp {m m' m''} h h' := by
    ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers m.val) (RingHom.ext fun b ↦ ?_)
    change awayTransition (leOfHom (h ≫ h')) (algebraMap B _ b) =
      awayTransition (leOfHom h') (awayTransition (leOfHom h) (algebraMap B _ b))
    rw [awayTransition_algebraMap, awayTransition_algebraMap, awayTransition_algebraMap]

instance (m : DvdIdx M) : Algebra B ((awayDiagram M).obj m) :=
  inferInstanceAs (Algebra B (Localization.Away m.val))

instance (m : DvdIdx M) : IsLocalization.Away m.val ((awayDiagram M).obj m) :=
  inferInstanceAs (IsLocalization.Away m.val (Localization.Away m.val))

theorem awayDiagram_hom_ext {m : DvdIdx M} {X : CommRingCat.{u}}
    {f g : (awayDiagram M).obj m ⟶ X}
    (h : ∀ b : B, f.hom (algebraMap B (Localization.Away m.val) b) =
      g.hom (algebraMap B (Localization.Away m.val) b)) : f = g := by
  ext1
  exact IsLocalization.ringHom_ext (Submonoid.powers m.val) (S := Localization.Away m.val)
    (RingHom.ext h)

variable (L : Type u) [CommRing L] [Algebra B L] [IsLocalization M L]

/-- The map `B[1/m] → L` for `m ∈ M`. -/
noncomputable def awayToLoc (m : B) (hm : m ∈ M) : Localization.Away m →+* L :=
  IsLocalization.Away.lift m (g := algebraMap B L) (IsLocalization.map_units L ⟨m, hm⟩)

@[simp]
theorem awayToLoc_algebraMap (m : B) (hm : m ∈ M) (b : B) :
    awayToLoc M L m hm (algebraMap B _ b) = algebraMap B L b :=
  IsLocalization.Away.lift_eq _ _ _

/-- The cocone `B[1/m] → L`. -/
noncomputable def awayCocone : Cocone (awayDiagram M) where
  pt := .of L
  ι :=
    { app m := CommRingCat.ofHom (awayToLoc M L m.val m.mem)
      naturality {m m'} h := awayDiagram_hom_ext M fun b ↦ by
        change awayToLoc M L m'.val m'.mem (awayTransition (leOfHom h) (algebraMap B _ b)) =
          awayToLoc M L m.val m.mem (algebraMap B _ b)
        rw [awayTransition_algebraMap, awayToLoc_algebraMap, awayToLoc_algebraMap] }

instance : Algebra B (awayCocone M L).pt := inferInstanceAs (Algebra B L)

instance : IsLocalization M (awayCocone M L).pt := inferInstanceAs (IsLocalization M L)

/-- `L = colim_{m ∈ M} B[1/m]`. -/
noncomputable def isColimitAwayCocone : IsColimit (awayCocone M L) := by
  let g (s : Cocone (awayDiagram M)) : B →+* s.pt :=
    (s.ι.app (DvdIdx.one M)).hom.comp (algebraMap B (Localization.Away (1 : B)))
  have hg (s : Cocone (awayDiagram M)) (m : DvdIdx M) (b : B) :
      g s b = (s.ι.app m).hom (algebraMap B (Localization.Away m.val) b) := by
    change (s.ι.app (DvdIdx.one M)).hom (algebraMap B _ b) = _
    rw [← s.w (homOfLE (DvdIdx.one_le M m))]
    change (s.ι.app m).hom (awayTransition (DvdIdx.one_le M m) (algebraMap B _ b)) = _
    rw [awayTransition_algebraMap]
  have hu (s : Cocone (awayDiagram M)) (y : M) : IsUnit (g s y) := by
    rw [hg s ⟨y, y.2⟩]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (y : B)) (y : B)).map
      (s.ι.app ⟨y, y.2⟩).hom
  refine
    { desc s := CommRingCat.ofHom (IsLocalization.lift (M := M) (S := L) (hu s))
      fac s m := awayDiagram_hom_ext M fun b ↦ ?_
      uniq s f hf := ?_ }
  · change IsLocalization.lift (M := M) (S := L) (hu s)
      (awayToLoc M L m.val m.mem (algebraMap B _ b)) = _
    rw [awayToLoc_algebraMap, IsLocalization.lift_eq, hg s m]
  · ext1
    refine IsLocalization.ringHom_ext M (RingHom.ext fun b ↦ ?_)
    have := congr(($(hf (DvdIdx.one M))).hom (algebraMap B (Localization.Away (1 : B)) b))
    change f.hom (awayToLoc M L _ (DvdIdx.one M).mem (algebraMap B _ b)) = _ at this
    refine Eq.trans ?_ (IsLocalization.lift_eq (M := M) (S := L) (hu s) b).symm
    exact (congrArg f.hom (awayToLoc_algebraMap M L _ _ b)).symm.trans this

/-- **Stacks `01ZC` for `Spec L = lim Spec B[1/m]`.** A morphism `a : Spec L ⟶ 𝒰` over `S`,
with `𝒰` locally of finite presentation over `S`, factors through `Spec B[1/m]` for some
`m ∈ M`. -/
@[stacks 01ZC "existence part, for `Spec M⁻¹B = lim Spec B[1/m]`"]
theorem exists_away_lift {S 𝒰 : Scheme.{u}} (p : 𝒰 ⟶ S) [LocallyOfFinitePresentation p]
    (b : Spec (.of B) ⟶ S) (a : Spec (.of L) ⟶ 𝒰)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫ b) :
    ∃ (m : B) (hm : m ∈ M) (g : Spec (.of (Localization.Away m)) ⟶ 𝒰),
      Spec.map (CommRingCat.ofHom (awayToLoc M L m hm)) ≫ g = a := by
  let D := (awayDiagram M).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (awayCocone M L).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (isColimitAwayCocone M L).op
  let t : D ⟶ (Functor.const _).obj S :=
    { app m := Spec.map (CommRingCat.ofHom (algebraMap B _)) ≫ b
      naturality {m m'} h := by
        simp only [D, Functor.comp_map, Functor.op_map, Functor.const_obj_map]
        rw [← Category.assoc]
        congr 1
        refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
        ext1
        exact awayTransition_comp (leOfHom h.unop) }
  have : ∀ {i j : (DvdIdx M)ᵒᵖ} (f : i ⟶ j), IsAffineHom (D.map f) := fun f ↦ by
    change IsAffineHom (Spec.map _)
    infer_instance
  have : ∀ i, CompactSpace (D.obj i) := fun i ↦ by
    change CompactSpace (Spec _)
    infer_instance
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i ↦ by
    change QuasiSeparatedSpace (Spec _)
    infer_instance
  obtain ⟨i, g, hg, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t p c
    hc a (by
      ext m
      simp only [NatTrans.comp_app, Functor.const_obj_obj, Functor.const_map_app]
      change Spec.map _ ≫ Spec.map _ ≫ b = a ≫ p
      rw [ha]
      rw [← Category.assoc]
      refine congrArg (· ≫ b) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_))
      ext1
      exact RingHom.ext (awayToLoc_algebraMap M L _ m.unop.mem))
  exact ⟨_, i.unop.mem, g, hg⟩

end Away

end PreimageFields
