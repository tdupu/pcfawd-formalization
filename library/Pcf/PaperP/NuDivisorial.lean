/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.BranchZero
public import Pcf.Bounding.AllCodimEtaleOfGoodCharZero
public import Pcf.Bounding.AllCodimCoreGood
public import Pcf.Bounding.DivisorLift
public import Pcf.Bounding.GlobalNormalizationNormal
public import Pcf.Bounding.GlobalNormalizationMorphism

/-!
# `prop:six-inclusions` (3): the divisorial part of `Branch₀^ν` is `Branch`

`latex/paper-p.tex`, Proposition `prop:six-inclusions`, item `item:nu-div` (working copy of
2026-11-11): *the union of the irreducible components of codimension one of `Branch₀^ν(g)` is
`Branch(g)`*, for `g` a finite surjective morphism of varieties over a field of characteristic
zero. Formalized for an endomorphism `f : X ⟶ X` (the only case in which `schemeBranchZeroNu` is
defined).

## Encoding

* `X̃ = Palomar.normalization X`, `ν = Palomar.normalizationMap X`, and the lift `f̃` of `f` is
  any `g` with `Palomar.IsNormalizationLift f g` (there is exactly one,
  `Palomar.existsUnique_isNormalizationLift`).
* `schemeBranchNu f` (`Branch(f)`, `def:branch-loci`): the union of the closed sets
  `closure {ν (f̃ y)}` over codimension-one points `y` of `X̃` (`Order.coheight y = 1`) with
  ramification index `e_{f̃}(y) = Palomar.ramificationIndexAt f̃ y > 1`; i.e. the union of the
  `ν`-images of the images of the critical divisors of `f̃`.
* `Branch₀^ν(f) = schemeBranchZeroNu f = ν(f̃(Supp Ω_{X̃/X̃}))`.
* "Union of the irreducible components of codimension one" is `⋃₀ codimOneComponentsOf`.
* "Variety over a field of characteristic zero" is: `X` integral, with `s : X ⟶ Spec k`
  locally of finite type, `k` a field with `CharZero k`. "Finite surjective" is `IsFinite f`
  and `IsDominant f`.

## Proof

As in the manuscript. Both sides are unions of `closure {E}` over codimension-one points `E` of
`X` (`divisorsIn_eq_codimOneComponentsOf`, as `Branch₀^ν` is closed and misses the generic
point). If `E = ν(f̃ x) ∈ Branch₀^ν` has codimension one, so does `x`
(`coheight_eq_one_of_finite_preimage` for `f̃ ≫ ν`); `X̃` is normal, so if `e_{f̃}(x) = 1` then
`f̃` is formally étale at `x` in characteristic zero
(`formallyEtale_of_ramificationIdx_eq_one_of_charZero`), contradicting `x ∈ Supp Ω`; and
`e ≥ 1` as `f̃` is quasi-finite. Conversely, `Branch ⊆ Branch₀^ν`
(`closure_normalizationMap_lift_subset_schemeBranchZeroNu`) and `ν(f̃ y)` has codimension one
(`coheight_apply_eq_one_of_finite_of_locallyOfFiniteType`).

Not imported by `Pcf.lean` (2026-11-10 Lean loop). Build with
`lake build Pcf.PaperP.NuDivisorial`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

variable {X : Scheme.{u}}

/-- The normalized branch locus `Branch(f)` of an endomorphism `f` of an integral scheme
(`def:branch-loci`, self-map case): the union of `closure {ν (f̃ y)}` over the lifts `f̃` of `f`
to the normalization and the codimension-one points `y` of `X̃` with `e_{f̃}(y) > 1`. -/
def schemeBranchNu [IsIntegral X] (f : X ⟶ X) : Set X :=
  ⋃ (g : Palomar.normalization X ⟶ Palomar.normalization X)
    (_ : Palomar.IsNormalizationLift f g) (y : Palomar.normalization X)
    (_ : Order.coheight y = 1 ∧ 1 < Palomar.ramificationIndexAt g y),
    closure {Palomar.normalizationMap X (g y)}

/-- A lift of a dominant `f` to a finite normalization is dominant: `ν(f̃ z) = f(ν z)` is the
generic point for `z` over the generic point, so `f̃ z` is the generic point of `X̃`. -/
theorem isDominant_of_isNormalizationLift [IsIntegral X] (f : X ⟶ X) [IsDominant f]
    [IsFinite (Palomar.normalizationMap X)]
    {g : Palomar.normalization X ⟶ Palomar.normalization X}
    (hg : Palomar.IsNormalizationLift f g) : IsDominant g := by
  have hgen : g (genericPoint (Palomar.normalization X)) =
      genericPoint (Palomar.normalization X) := by
    apply eq_genericPoint_of_map_eq_genericPoint_of_isFinite (Palomar.normalizationMap X)
    rw [← Scheme.Hom.comp_apply, hg.1, Scheme.Hom.comp_apply,
      map_genericPoint_eq_of_isDominant, map_genericPoint_eq_of_isDominant]
  constructor
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  have h := (genericPoint_spec (Palomar.normalization X)).specializes (Set.mem_univ z)
  rw [specializes_iff_mem_closure] at h
  exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨_, hgen⟩)) h

/-- **`prop:six-inclusions` (3) (`item:nu-div`).** For a finite dominant endomorphism `f` of an
integral scheme `X` locally of finite type over a field `k` of characteristic zero, the union of
the codimension-one irreducible components of `Branch₀^ν(f)` is the normalized branch locus
`Branch(f)`. -/
theorem sUnion_codimOneComponentsOf_schemeBranchZeroNu [IsIntegral X] (k : Type u) [Field k]
    [CharZero k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : X ⟶ X) [IsFinite f]
    [IsDominant f] :
    ⋃₀ codimOneComponentsOf (schemeBranchZeroNu f) = schemeBranchNu f := by
  have : IsFinite (Palomar.normalizationMap X) := schemeGlobalNormalizationMap_isFinite X k s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨g₀, hg₀, huniq⟩ := Palomar.existsUnique_isNormalizationLift f
  have : IsFinite g₀ := isFinite_of_isNormalizationLift f hg₀
  have : IsDominant g₀ := isDominant_of_isNormalizationLift f hg₀
  set ν := Palomar.normalizationMap X
  have heq : schemeBranchZeroNu f = ν '' schemeBranchZeroFull g₀ := by
    ext y
    simp only [schemeBranchZeroNu, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, hy⟩
      rwa [huniq g hg] at hy
    · exact fun hy ↦ ⟨g₀, hg₀, hy⟩
  have hBr : schemeBranchNu f = ⋃ (y : Palomar.normalization X)
      (_ : Order.coheight y = 1 ∧ 1 < Palomar.ramificationIndexAt g₀ y), closure {ν (g₀ y)} := by
    ext z
    simp only [schemeBranchNu, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, y, hy, hz⟩
      obtain rfl := huniq g hg
      exact ⟨y, hy, hz⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨g₀, hg₀, y, hy, hz⟩
  have hclosed : IsClosed (schemeBranchZeroNu f) := isClosed_schemeBranchZeroNu k s f
  have hgen : genericPoint X ∉ schemeBranchZeroNu f := by
    rw [heq]
    rintro ⟨z, hz, hνz⟩
    obtain rfl := eq_genericPoint_of_map_eq_genericPoint_of_isFinite ν z hνz
    have : CharZero ((Palomar.normalization X).presheaf.stalk
        (genericPoint (Palomar.normalization X))) := charZero_stalk_of_field k (ν ≫ s) _
    exact genericPoint_notMem_schemeBranchZeroFull g₀ hz
  rw [← divisorsIn_eq_codimOneComponentsOf hclosed hgen, sUnion_divisorsIn, hBr]
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun E hE ↦ ?_
    have hEB : E.1 ∈ schemeBranchZeroNu f := hE (subset_closure rfl)
    rw [heq] at hEB
    obtain ⟨_, ⟨x, hx, rfl⟩, hxE⟩ := hEB
    have hx1 : Order.coheight x = 1 :=
      coheight_eq_one_of_finite_preimage (g₀ ≫ ν) x (by rw [Scheme.Hom.comp_apply, hxE]; exact E.2)
    have he : 1 < Palomar.ramificationIndexAt g₀ x := by
      by_contra hle
      have hpos := schemeDivisorRamificationIdx_pos g₀ ⟨x, hx1⟩
      have hle' : ¬ 1 < schemeDivisorRamificationIdx g₀ ⟨x, hx1⟩ := hle
      have he1 : schemeDivisorRamificationIdx g₀ ⟨x, hx1⟩ = 1 := by omega
      exact schemeCriticalZeroFull_subset_one g₀ hx
        (formallyEtale_of_ramificationIdx_eq_one_of_charZero k (ν ≫ s) g₀ ⟨x, hx1⟩ he1)
    rw [← hxE]
    exact Set.subset_iUnion₂ (s := fun y (_ : Order.coheight y = 1 ∧
      1 < Palomar.ramificationIndexAt g₀ y) ↦ closure {ν (g₀ y)}) x ⟨hx1, he⟩
  · refine Set.iUnion₂_subset fun y ⟨hy1, he⟩ ↦ ?_
    have hE : Order.coheight (ν (g₀ y)) = 1 := by
      rw [← Scheme.Hom.comp_apply]
      exact coheight_apply_eq_one_of_finite_of_locallyOfFiniteType k s (g₀ ≫ ν) ⟨y, hy1⟩
    refine Set.subset_iUnion₂_of_subset (⟨ν (g₀ y), hE⟩ : SchemeDivisorPoint X) ?_ subset_rfl
    exact closure_normalizationMap_lift_subset_schemeBranchZeroNu k s f hg₀ y he

end Pcf.PaperP
