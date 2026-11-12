/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverFinEtGlobal

/-!
# Spreading out objects, morphisms and finite étale morphisms (EGA IV §8, §17)

* `exists_spreadModel` (Stacks `01ZM`, objects) — a quasi-compact `K`-scheme locally of finite
  type has a model over some `R[1/s]` (`exists_spreadModel'`, by gluing affine models).
* `SpreadModel.exists_hom` (Stacks `01ZC`) — a `K`-morphism between generic fibres of models
  extends to the models after enlarging `s`.
* `SpreadModel.exists_isFinite_etale` (Stacks `01ZO`, `07RP`) — an extension of a finite étale
  morphism is finite étale after enlarging `s` (`exists_isFinite_etale'`, chart by chart).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

variable (R) in
/-- **Spreading out a scheme** (Stacks `01ZM`, the object part; EGA IV 8.8.2). A `K`-scheme
`q : Y ⟶ Spec K` quasi-compact and locally of finite type has a model (quasi-compact,
quasi-separated, locally of finite presentation) over `R[1/s]` for some `s ≠ 0`. -/
@[stacks 01ZM "object part, for `Spec K = lim Spec R[1/s]`"]
theorem exists_spreadModel {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K))
    [QuasiCompact q] [LocallyOfFiniteType q] :
    ∃ (s : R) (hs : s ≠ 0), Nonempty (SpreadModel q s hs) :=
  exists_spreadModel' R q

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

/-- **Spreading out finite étale morphisms** (Stacks `01ZO`, `07RP`; EGA IV 8.10.5, 17.7.8).
If a morphism of models `F` over `R[1/s]` restricts to a finite étale morphism `f` of generic
fibres, then its base change to `R[1/(s r)]` is finite étale for some `r` with `s r ≠ 0`. -/
@[stacks 07RP "with `01ZO`, for `Spec K = lim Spec R[1/s]`"]
theorem exists_isFinite_etale {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (f : Y ⟶ Z) (hf : f ≫ q' = q)
    (hFf : M.y ≫ F = f ≫ N.y) [IsFinite f] [Etale f] :
    ∃ (r : R) (hsr : s * r ≠ 0),
      IsFinite (baseChangeHom F hF r hsr) ∧ Etale (baseChangeHom F hF r hsr) :=
  exists_isFinite_etale' F hF f hf hFf

end SpreadModel

end PreimageFields
