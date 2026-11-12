/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverModel
public import PreimageFields.SpreadLimit
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Spreading out a morphism between generic fibres of models (Stacks `01ZC`)

`Spec K` is the cofiltered limit of `Spec R[1/(s r)]`, `r ≠ 0` ordered by divisibility, and the
generic fibre `Y` of a model `𝒴` over `R[1/s]` is the limit of the base changes
`𝒴 ×_{R[1/s]} Spec R[1/(s r)]`. Mathlib's `01ZC`
(`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`) then spreads out morphisms.

* `awayMulDiagram` — `r ↦ R[1/(s r)]`; `isColimitAwayMulCocone` — `K = colim R[1/(s r)]`.
* `SpreadModel.diagram` — `r ↦ 𝒴 ×_{R[1/s]} Spec R[1/(s r)]`; `SpreadModel.isLimitCone` — the
  generic fibre is its limit.
* `SpreadModel.exists_hom'` — the factorization (Stacks `01ZC`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

section Diagram

variable {s : R} (hs : s ≠ 0)

theorem mul_ne_zero_of_dvdIdx (hs : s ≠ 0) (r : DvdIdx (nonZeroDivisors R)) : s * r.val ≠ 0 :=
  mul_ne_zero hs (nonZeroDivisors.ne_zero r.mem)

theorem awaySubalgebra_le_of_dvdIdx {r r' : DvdIdx (nonZeroDivisors R)} (h : r ≤ r') :
    awaySubalgebra K (s * r.val) (mul_ne_zero_of_dvdIdx hs r) ≤
      awaySubalgebra K (s * r'.val) (mul_ne_zero_of_dvdIdx hs r') :=
  awaySubalgebra_le_of_dvd _ _ (mul_dvd_mul_left s h)

omit [IsDedekindDomain R] [IsFractionRing R K] in
theorem dvdIdx_exists_ge (a b : DvdIdx (nonZeroDivisors R)) : ∃ c, a ≤ c ∧ b ≤ c :=
  ⟨⟨a.val * b.val, mul_mem a.mem b.mem⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

variable (K) in
/-- The diagram `r ↦ R[1/(s r)]` over the nonzero `r ∈ R` ordered by divisibility. -/
noncomputable def awayMulDiagram : DvdIdx (nonZeroDivisors R) ⥤ CommRingCat.{u} where
  obj r := .of (awaySubalgebra K (s * r.val) (mul_ne_zero_of_dvdIdx hs r))
  map {_ _} h := CommRingCat.ofHom
    (Subalgebra.inclusion (awaySubalgebra_le_of_dvdIdx hs (leOfHom h))).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (K) in
/-- The cocone `R[1/(s r)] ⊆ K`. -/
noncomputable def awayMulCocone : Cocone (awayMulDiagram K hs) where
  pt := .of K
  ι := { app r := CommRingCat.ofHom (awaySubalgebra K (s * r.val) _).val.toRingHom }

/-- Every `x ∈ K` lies in some `R[1/(s r)]`. -/
theorem exists_mem_awayMul (x : K) :
    ∃ r : DvdIdx (nonZeroDivisors R),
      x ∈ awaySubalgebra K (s * r.val) (mul_ne_zero_of_dvdIdx hs r) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  refine ⟨⟨b, hb⟩, (mem_awaySubalgebra_iff _ _).mpr ⟨a * s, 1, ?_⟩⟩
  have hs0 := algebraMap_ne_zero (K := K) hs
  have hb0 := algebraMap_ne_zero (K := K) (nonZeroDivisors.ne_zero hb)
  simp only [map_mul, pow_one]
  field_simp

/-- **`K = colim R[1/(s r)]`.** -/
noncomputable def isColimitAwayMulCocone : IsColimit (awayMulCocone K hs) := by
  classical
  let A (r : DvdIdx (nonZeroDivisors R)) :=
    awaySubalgebra K (s * r.val) (mul_ne_zero_of_dvdIdx hs r)
  have hmono {r r' : DvdIdx (nonZeroDivisors R)} (h : r ≤ r') : A r ≤ A r' :=
    awaySubalgebra_le_of_dvdIdx hs h
  let ρ (x : K) : DvdIdx (nonZeroDivisors R) := (exists_mem_awayMul hs x).choose
  have hρ (x : K) : x ∈ A (ρ x) := (exists_mem_awayMul hs x).choose_spec
  -- the value of a cocone at `x ∈ K` does not depend on the chosen `r`
  have key (c : Cocone (awayMulDiagram K hs)) (r r' : DvdIdx (nonZeroDivisors R)) (x : K)
      (hx : x ∈ A r)
      (hx' : x ∈ A r') : (c.ι.app r).hom ⟨x, hx⟩ = (c.ι.app r').hom ⟨x, hx'⟩ := by
    obtain ⟨r'', h, h'⟩ := dvdIdx_exists_ge r r'
    rw [← c.w (homOfLE h), ← c.w (homOfLE h')]
    rfl
  let desc (c : Cocone (awayMulDiagram K hs)) : K →+* c.pt :=
    { toFun x := (c.ι.app (ρ x)).hom ⟨x, hρ x⟩
      map_one' := by
        rw [key c (ρ 1) (DvdIdx.one _) 1 (hρ 1) (one_mem _)]
        exact map_one _
      map_mul' x y := by
        obtain ⟨r, hx, hy⟩ := dvdIdx_exists_ge (ρ x) (ρ y)
        rw [key c (ρ (x * y)) r _ (hρ _) (mul_mem (hmono hx (hρ x)) (hmono hy (hρ y))),
          key c (ρ x) r x (hρ x) (hmono hx (hρ x)), key c (ρ y) r y (hρ y) (hmono hy (hρ y)),
]
        exact map_mul (c.ι.app r).hom ⟨x, _⟩ ⟨y, _⟩
      map_zero' := by
        rw [key c (ρ 0) (DvdIdx.one _) 0 (hρ 0) (zero_mem _)]
        exact map_zero _
      map_add' x y := by
        obtain ⟨r, hx, hy⟩ := dvdIdx_exists_ge (ρ x) (ρ y)
        rw [key c (ρ (x + y)) r _ (hρ _) (add_mem (hmono hx (hρ x)) (hmono hy (hρ y))),
          key c (ρ x) r x (hρ x) (hmono hx (hρ x)), key c (ρ y) r y (hρ y) (hmono hy (hρ y)),
]
        exact map_add (c.ι.app r).hom ⟨x, _⟩ ⟨y, _⟩ }
  refine
    { desc c := CommRingCat.ofHom (desc c)
      fac c r := ?_
      uniq c m hm := ?_ }
  · ext x
    exact key c (ρ x.1) r x.1 (hρ x.1) x.2
  · ext x
    have := congr(($(hm (ρ x))).hom ⟨x, hρ x⟩)
    exact this

end Diagram

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

variable (hs) in
/-- `r ↦ Spec R[1/(s r)]`. -/
noncomputable abbrev baseDiagram : (DvdIdx (nonZeroDivisors R))ᵒᵖ ⥤ Scheme.{u} :=
  (awayMulDiagram K hs).op ⋙ Scheme.Spec

theorem baseDiagram_map_awayIncl {r r' : (DvdIdx (nonZeroDivisors R))ᵒᵖ} (h : r ⟶ r') :
    (baseDiagram (K := K) hs).map h ≫
        awayIncl K hs r'.unop.val (mul_ne_zero_of_dvdIdx hs r'.unop) =
      awayIncl K hs r.unop.val (mul_ne_zero_of_dvdIdx hs r.unop) := by
  erw [← Spec.map_comp]
  rfl

theorem awayGeneric_baseDiagram_map {r r' : (DvdIdx (nonZeroDivisors R))ᵒᵖ} (h : r ⟶ r') :
    awayGeneric K (s * r.unop.val) (mul_ne_zero_of_dvdIdx hs r.unop) ≫
        (baseDiagram (K := K) hs).map h =
      awayGeneric K (s * r'.unop.val) (mul_ne_zero_of_dvdIdx hs r'.unop) := by
  erw [← Spec.map_comp]
  rfl

/-- `r ↦ 𝒴 ×_{R[1/s]} Spec R[1/(s r)]`. -/
noncomputable abbrev diagram (M : SpreadModel q s hs) :
    (DvdIdx (nonZeroDivisors R))ᵒᵖ ⥤ Scheme.{u} where
  obj r := pullback M.p (awayIncl K hs r.unop.val (mul_ne_zero_of_dvdIdx hs r.unop))
  map {r r'} h := pullback.map _ _ _ _ (𝟙 _) ((baseDiagram (K := K) hs).map h) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id]; exact (baseDiagram_map_awayIncl h).symm)
  map_id r := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [pullback.lift_snd, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {r r' r''} h h' := by
    refine pullback.hom_ext ?_ ?_
    · simp only [pullback.lift_fst, Category.comp_id, Category.assoc]
    · simp only [pullback.lift_snd, Category.assoc, CategoryTheory.Functor.map_comp]
      erw [pullback.lift_snd_assoc]
      exact (Category.assoc _ _ _).symm

variable (hs) in
/-- `Spec K = lim Spec R[1/(s r)]`, as a cone. -/
noncomputable abbrev baseCone : Cone (baseDiagram (K := K) hs) :=
  Scheme.Spec.mapCone (awayMulCocone K hs).op

variable (hs) in
/-- `Spec K = lim Spec R[1/(s r)]`. -/
noncomputable def isLimitBaseCone : IsLimit (baseCone (K := K) hs) :=
  isLimitOfPreserves Scheme.Spec (isColimitAwayMulCocone hs).op

theorem baseCone_π_app (r : (DvdIdx (nonZeroDivisors R))ᵒᵖ) :
    (baseCone (K := K) hs).π.app r =
      awayGeneric K (s * r.unop.val) (mul_ne_zero_of_dvdIdx hs r.unop) :=
  rfl

theorem diagram_map_fst (M : SpreadModel q s hs) {r r' : (DvdIdx (nonZeroDivisors R))ᵒᵖ}
    (h : r ⟶ r') : M.diagram.map h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem diagram_map_snd (M : SpreadModel q s hs) {r r' : (DvdIdx (nonZeroDivisors R))ᵒᵖ}
    (h : r ⟶ r') :
    M.diagram.map h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (baseDiagram (K := K) hs).map h :=
  pullback.lift_snd _ _ _

/-- The generic fibre `Y` as a cone over `M.diagram`. -/
noncomputable def cone (M : SpreadModel q s hs) : Cone M.diagram where
  pt := Y
  π :=
    { app r := (M.baseChange r.unop.val (mul_ne_zero_of_dvdIdx hs r.unop)).y
      naturality {r r'} h := by
        refine (Category.id_comp _).trans (pullback.hom_ext ?_ ?_)
        · refine (pullback.lift_fst _ _ _).trans ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (M.diagram_map_fst h)).symm
          exact (pullback.lift_fst _ _ _).symm
        · refine (pullback.lift_snd _ _ _).trans ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (M.diagram_map_snd h)).symm
          refine Eq.trans ?_ (Category.assoc _ _ _)
          refine Eq.trans ?_ (congrArg (· ≫ _) (pullback.lift_snd _ _ _)).symm
          exact (congrArg (q ≫ ·) (awayGeneric_baseDiagram_map h).symm).trans
            (Category.assoc _ _ _).symm }

theorem cone_π_app_fst (M : SpreadModel q s hs) (r : (DvdIdx (nonZeroDivisors R))ᵒᵖ) :
    M.cone.π.app r ≫ pullback.fst _ _ = M.y :=
  pullback.lift_fst _ _ _

theorem cone_π_app_snd (M : SpreadModel q s hs) (r : (DvdIdx (nonZeroDivisors R))ᵒᵖ) :
    M.cone.π.app r ≫ pullback.snd _ _ =
      q ≫ awayGeneric K (s * r.unop.val) (mul_ne_zero_of_dvdIdx hs r.unop) :=
  pullback.lift_snd _ _ _

/-- **The generic fibre is the limit of the base changes** `𝒴 ×_{R[1/s]} Spec R[1/(s r)]`. -/
noncomputable def isLimitCone (M : SpreadModel q s hs) : IsLimit M.cone := by
  let one : (DvdIdx (nonZeroDivisors R))ᵒᵖ := Opposite.op (DvdIdx.one _)
  have toOne (r : (DvdIdx (nonZeroDivisors R))ᵒᵖ) : r ⟶ one :=
    (homOfLE (DvdIdx.one_le _ r.unop)).op
  let bcone (T : Cone M.diagram) : Cone (baseDiagram (K := K) hs) :=
    { pt := T.pt
      π :=
        { app r := T.π.app r ≫ pullback.snd _ _
          naturality {r r'} h := by
            refine (Category.id_comp _).trans ?_
            erw [← T.w h]
            exact (Category.assoc _ _ _).trans ((congrArg (T.π.app r ≫ ·)
              (M.diagram_map_snd h)).trans (Category.assoc _ _ _).symm) } }
  let ℓ (T : Cone M.diagram) : T.pt ⟶ Spec (.of K) := (isLimitBaseCone (K := K) hs).lift (bcone T)
  have hℓ (T : Cone M.diagram) (r) : ℓ T ≫ awayGeneric K (s * r.unop.val)
      (mul_ne_zero_of_dvdIdx hs r.unop) = T.π.app r ≫ pullback.snd _ _ :=
    (isLimitBaseCone (K := K) hs).fac (bcone T) r
  have hfst (T : Cone M.diagram) (r) :
      T.π.app r ≫ pullback.fst _ _ = T.π.app one ≫ pullback.fst _ _ := by
    erw [← T.w (toOne r), Category.assoc, diagram_map_fst]
  have hcomp (T : Cone M.diagram) :
      (T.π.app one ≫ pullback.fst _ _) ≫ M.p = ℓ T ≫ awayGeneric K s hs := by
    erw [← awayGeneric_comp_awayIncl hs 1 (mul_ne_zero_of_dvdIdx hs (DvdIdx.one _)),
      ← Category.assoc, hℓ T one, Category.assoc, Category.assoc, pullback.condition]
    rfl
  refine
    { lift T := M.isPullback.lift _ _ (hcomp T)
      fac T r := pullback.hom_ext ?_ ?_
      uniq T m hm := M.isPullback.hom_ext ?_ ?_ }
  · erw [Category.assoc, cone_π_app_fst, IsPullback.lift_fst]
    exact (hfst T r).symm
  · erw [Category.assoc, cone_π_app_snd, ← Category.assoc, IsPullback.lift_snd, hℓ]
  · erw [IsPullback.lift_fst, ← hm one, Category.assoc, cone_π_app_fst]
    try rfl
  · erw [IsPullback.lift_snd]
    refine (isLimitBaseCone (K := K) hs).hom_ext fun r ↦ ?_
    change (m ≫ q) ≫ awayGeneric K _ _ = ℓ T ≫ awayGeneric K _ _
    erw [hℓ, ← hm r, Category.assoc, Category.assoc, cone_π_app_snd]
    try rfl

/-- The structure maps `𝒴 ×_{R[1/s]} Spec R[1/(s r)] → Spec R[1/s]`. -/
noncomputable def diagramToBase (M : SpreadModel q s hs) :
    M.diagram ⟶ (Functor.const _).obj (Spec (.of (awaySubalgebra K s hs))) where
  app r := pullback.fst _ _ ≫ M.p
  naturality {r r'} h := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M.p) (M.diagram_map_fst h))

theorem isPullback_diagram_map (M : SpreadModel q s hs) {r r' : (DvdIdx (nonZeroDivisors R))ᵒᵖ}
    (h : r ⟶ r') :
    IsPullback (M.diagram.map h) (pullback.snd _ _) (pullback.snd _ _)
      ((baseDiagram (K := K) hs).map h) := by
  refine IsPullback.of_right ?_ (M.diagram_map_snd h) (IsPullback.of_hasPullback _ _)
  have e : M.diagram.map h ≫ pullback.fst _ _ = pullback.fst _ _ := M.diagram_map_fst h
  have e' := baseDiagram_map_awayIncl (K := K) (hs := hs) h
  rw [e]
  convert IsPullback.of_hasPullback M.p
    (awayIncl K hs r.unop.val (mul_ne_zero_of_dvdIdx hs r.unop)) using 1
  exact e'

instance isAffineHom_diagram_map (M : SpreadModel q s hs)
    {i j : (DvdIdx (nonZeroDivisors R))ᵒᵖ} (g : i ⟶ j) : IsAffineHom (M.diagram.map g) :=
  MorphismProperty.of_isPullback (M.isPullback_diagram_map g).flip
    (show IsAffineHom (Spec.map _) from inferInstance)

instance compactSpace_diagram_obj (M : SpreadModel q s hs)
    (i : (DvdIdx (nonZeroDivisors R))ᵒᵖ) : CompactSpace (M.diagram.obj i) :=
  inferInstanceAs (CompactSpace (Limits.pullback M.p
    (awayIncl K hs i.unop.val (mul_ne_zero_of_dvdIdx hs i.unop))).carrier)

instance quasiSeparatedSpace_diagram_obj (M : SpreadModel q s hs)
    (i : (DvdIdx (nonZeroDivisors R))ᵒᵖ) : QuasiSeparatedSpace (M.diagram.obj i) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd M.p (awayIncl K hs _ _))

/-- **Spreading out a morphism** (Stacks `01ZC`, existence part). A `K`-morphism `f : Y ⟶ Z`
between the generic fibres of two models over `R[1/s]` extends to a morphism of the models
over `R[1/(s r)]` for some `r` with `s r ≠ 0`. -/
@[stacks 01ZC "existence part, for `Spec K = lim Spec R[1/s]`"]
theorem exists_hom (M : SpreadModel q s hs) (N : SpreadModel q' s hs) (f : Y ⟶ Z)
    (hf : f ≫ q' = q) :
    ∃ (r : R) (hsr : s * r ≠ 0) (F : (M.baseChange r hsr).obj ⟶ (N.baseChange r hsr).obj),
      F ≫ (N.baseChange r hsr).p = (M.baseChange r hsr).p ∧
        (M.baseChange r hsr).y ≫ F = f ≫ (N.baseChange r hsr).y := by
  obtain ⟨i, g, hg, hgp⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    M.diagram M.diagramToBase N.p M.cone M.isLimitCone (f ≫ N.y) (by
      ext r
      change M.cone.π.app r ≫ pullback.fst _ _ ≫ M.p = (f ≫ N.y) ≫ N.p
      erw [← Category.assoc, cone_π_app_fst, M.isPullback.w, Category.assoc, N.isPullback.w,
        reassoc_of% hf])
  refine ⟨i.unop.val, mul_ne_zero_of_dvdIdx hs i.unop, pullback.lift g (pullback.snd _ _) ?_,
    pullback.lift_snd _ _ _, ?_⟩
  · exact hgp.trans pullback.condition
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (hg.trans ((congrArg (f ≫ ·) (y_baseChangeFst N _ _)).symm.trans
          (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans ((congrArg (· ≫ _) hf).symm.trans
          ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
            (Category.assoc _ _ _).symm)))))

end SpreadModel

end PreimageFields
