/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.CurveFullBranch

/-!
# Full PCF implies divisorial PCF

The unlabelled paragraph following `lem:star-pcf-closed` in
`latex/paper-p.tex` asserts that full `0`-PCF implies `0^div`-PCF and
full `1`-PCF implies `1^div`-PCF. The closed full postcritical locus
contains the orbit of every divisorial branch point. Since it omits the
generic point, it has only finitely many codimension-one points.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Pcf.PaperP

set_option linter.style.haveILetI false

/-- A full PCF condition for a closed branch locus implies finiteness of the
divisorial postcritical set, provided its branch divisor points lie in the
full branch locus. This is the common argument for `i = 0, 1`. -/
theorem isSchemeUnnormalizedPCF_of_isStarPCF
    (i : Bool) (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (B : Set X) (hBclosed : IsClosed B) (hBgen : genericPoint X ∉ B)
    (hbranch : Subtype.val '' schemeUnnormalizedBranch i f ⊆ B)
    (hpcf : IsStarPCF B f) :
    IsSchemeUnnormalizedPCF i k s f := by
  let P : Set X := schemePostcriticalFull B f
  have hPclosed : IsClosed P :=
    isClosed_schemePostcriticalFull_of_isStarPCF f hBclosed hpcf
  have hPgen : genericPoint X ∉ P := by
    intro h
    obtain ⟨n, x, hx, hxn⟩ := Set.mem_iUnion.mp h
    have hxgen : x = genericPoint X :=
      eq_genericPoint_of_iterate_eq_genericPoint_of_isFinite f n x hxn
    exact hBgen (hxgen ▸ hx)
  have hfinite : {x : X | x ∈ P ∧ Order.coheight x = 1}.Finite :=
    finite_coheight_one_of_isClosed P hPclosed hPgen
  have hval : (Subtype.val '' schemeUnnormalizedPostcriticalSet i k s f).Finite := by
    apply hfinite.subset
    rintro x ⟨D, hD, rfl⟩
    refine ⟨?_, D.2⟩
    have hD' : D.1 ∈ Subtype.val '' schemeUnnormalizedPostcriticalSet i k s f :=
      ⟨D, hD, rfl⟩
    rw [val_image_unnormalizedPostcriticalSet_eq_iterates i k s f] at hD'
    obtain ⟨n, y, hy, hny⟩ := Set.mem_iUnion.mp hD'
    exact Set.mem_iUnion.mpr ⟨n, y, hbranch hy, hny⟩
  exact hval.of_finite_image Subtype.val_injective.injOn

/-- If a closed full branch locus consists exactly of the divisorial branch
points on a curve, finite divisorial postcritical orbit implies full PCF.
This common proof works for both `i = 0` and `i = 1`. -/
theorem isStarPCF_of_isSchemeUnnormalizedPCF_curve
    (i : Bool) (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (B : Set X) (hBclosed : IsClosed B)
    (hdim : ∀ y : X, Order.coheight y ≤ 1)
    (hbranch : B = Subtype.val '' schemeUnnormalizedBranch i f)
    (hpcf : IsSchemeUnnormalizedPCF i k s f) :
    IsStarPCF B f := by
  let S : Set X := Subtype.val '' schemeUnnormalizedPostcriticalSet i k s f
  have hfinite : S.Finite := hpcf.image _
  have hclosed : IsClosed S := by
    have hS : S = ⋃ y ∈ S, ({y} : Set X) := by ext y; simp
    rw [hS]
    apply hfinite.isClosed_biUnion
    intro y hy
    obtain ⟨D, _, rfl⟩ := hy
    exact isClosed_singleton_of_coheight_one_of_le_one hdim D.2
  have hpost : schemePostcriticalFull B f = S := by
    calc
      schemePostcriticalFull B f =
          ⋃ n : ℕ, (f : X → X)^[n] ''
            (Subtype.val '' schemeUnnormalizedBranch i f) := by
        rw [schemePostcriticalFull, hbranch]
      _ = S := (val_image_unnormalizedPostcriticalSet_eq_iterates i k s f).symm
  exact isStarPCF_of_isClosed_schemePostcriticalFull f hBclosed (hpost ▸ hclosed)

/-- A finite scheme self-map takes the closure of a point to the closure of
its image under every iterate. -/
private theorem iterate_image_pointClosure_fullPCF
    {X : Scheme.{u}} (f : X ⟶ X) [IsFinite f]
    (n : ℕ) (x : X) :
    (f : X → X)^[n] '' closure ({x} : Set X) =
      closure ({(f : X → X)^[n] x} : Set X) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ']
      change (fun y => f ((f : X → X)^[n] y)) '' closure ({x} : Set X) = _
      rw [← Set.image_image, ih]
      simpa only [Set.image_singleton, Function.comp_apply] using
        (f.isClosedMap.closure_image_eq_of_continuous f.continuous
          ({(f : X → X)^[n] x} : Set X)).symm

/-- If the full branch locus is precisely the union of its divisorial
branch components, finite divisorial postcritical orbit makes the full
postcritical locus a finite union of closed integral effective divisors. -/
theorem isStarPCF_of_isSchemeUnnormalizedPCF_of_branch_divisorial
    (i : Bool) (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (B : Set X) (hBclosed : IsClosed B)
    (hbranch : B = ⋃ D ∈ schemeUnnormalizedBranch i f, closure ({D.1} : Set X))
    (hpcf : IsSchemeUnnormalizedPCF i k s f) :
    IsStarPCF B f := by
  let S : Set (SchemeDivisorPoint X) := schemeUnnormalizedPostcriticalSet i k s f
  have hfinite : S.Finite := hpcf
  have hval (n : ℕ) (D : SchemeDivisorPoint X) :
      (schemeDivisorIterateOfFiniteType k s f n D).1 = (f : X → X)^[n] D.1 := by
    rw [schemeDivisorIterateOfFiniteType_val]
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [pow_succ', End.mul_asHom, Scheme.Hom.comp_apply,
          Function.iterate_succ_apply', ih]
  have hpost : schemePostcriticalFull B f =
      ⋃ D ∈ S, closure ({D.1} : Set X) := by
    ext y
    constructor
    · intro hy0
      change y ∈ ⋃ n : ℕ, (f : X → X)^[n] '' B at hy0
      obtain ⟨n, hy⟩ := Set.mem_iUnion.mp hy0
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hbranch] at hx
      obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx
      have hQ : schemeDivisorIterateOfFiniteType k s f n D ∈ S :=
        Set.mem_iUnion.mpr ⟨n, D, hD, rfl⟩
      have hy : (f : X → X)^[n] x ∈
          closure ({(f : X → X)^[n] D.1} : Set X) := by
        rw [← iterate_image_pointClosure_fullPCF f n D.1]
        exact ⟨x, hxD, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨_, hQ, (hval n D) ▸ hy⟩
    · intro hy
      obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨n, D, hD, rfl⟩ := Set.mem_iUnion.mp hQ
      rw [hval n D, ← iterate_image_pointClosure_fullPCF f n D.1] at hyQ
      obtain ⟨x, hxD, rfl⟩ := hyQ
      have hxB : x ∈ B := by
        rw [hbranch]
        exact Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
      exact Set.mem_iUnion.mpr ⟨n, x, hxB, rfl⟩
  have hclosed : IsClosed (⋃ D ∈ S, closure ({D.1} : Set X)) := by
    apply hfinite.isClosed_biUnion
    intro D _
    exact isClosed_closure
  exact isStarPCF_of_isClosed_schemePostcriticalFull f hBclosed (hpost ▸ hclosed)

/-- In characteristic zero, full `0`-PCF implies `0^div`-PCF for the same
finite dominant endomorphism of the original integral scheme. -/
theorem isSchemeUnnormalizedPCF_zero_of_isStarPCF_branchZeroFull
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : IsStarPCF (schemeBranchZeroFull f) f) :
    IsSchemeUnnormalizedPCF false k s f := by
  letI (U : X.affineOpens) : Algebra k Γ(X, U) :=
    schemeAffineAlgebraOfField k s U
  letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
    charZero_stalk_of_field k s (genericPoint X)
  apply isSchemeUnnormalizedPCF_of_isStarPCF false k s f
    (schemeBranchZeroFull f) (isClosed_schemeBranchZeroFull f)
    (genericPoint_notMem_schemeBranchZeroFull f) ?_ hpcf
  rintro x ⟨D, hD, rfl⟩
  change D ∈ schemeUnnormalizedBranchZero f at hD
  rw [schemeUnnormalizedBranchZero_eq_divisors_in_full f k] at hD
  exact hD (subset_closure (by simp))

/-- In characteristic zero, full `1`-PCF implies `1^div`-PCF for the same
finite dominant endomorphism of the original integral scheme. -/
theorem isSchemeUnnormalizedPCF_one_of_isStarPCF_branchOneFull
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : IsStarPCF (schemeBranchOneFull f) f) :
    IsSchemeUnnormalizedPCF true k s f := by
  letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
    charZero_stalk_of_field k s (genericPoint X)
  apply isSchemeUnnormalizedPCF_of_isStarPCF true k s f
    (schemeBranchOneFull f) (isClosed_schemeBranchOneFull f)
    (genericPoint_notMem_schemeBranchOneFull f) ?_ hpcf
  rintro x ⟨D, hD, rfl⟩
  change D ∈ schemeUnnormalizedBranchOne f at hD
  rw [schemeUnnormalizedBranchOne_eq_divisors_in_full f] at hD
  exact hD (subset_closure (by simp))

/-- If the full `Branch₀` locus equals its codimension-one divisorial part,
full `0`-PCF and `0^div`-PCF agree, in any dimension. -/
theorem isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_of_divisorial
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hdiv : schemeBranchZeroFull f =
      ⋃₀ codimOneComponentsOf (schemeBranchZeroFull f)) :
    IsStarPCF (schemeBranchZeroFull f) f ↔
      IsSchemeUnnormalizedPCF false k s f := by
  constructor
  · exact isSchemeUnnormalizedPCF_zero_of_isStarPCF_branchZeroFull k s f
  · intro hpcf
    letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
      charZero_stalk_of_field k s (genericPoint X)
    letI (U : X.affineOpens) : Algebra k Γ(X, U) :=
      schemeAffineAlgebraOfField k s U
    apply isStarPCF_of_isSchemeUnnormalizedPCF_of_branch_divisorial false k s f
      (schemeBranchZeroFull f) (isClosed_schemeBranchZeroFull f) ?_ hpcf
    simpa only [schemeUnnormalizedBranch, Bool.false_eq_true, ↓reduceIte] using
      hdiv.trans (iUnion_schemeUnnormalizedBranchZero_eq f k).symm

/-- If the full `Branch₁` locus equals its codimension-one divisorial part,
full `1`-PCF and `1^div`-PCF agree, in any dimension. -/
theorem isStarPCF_branchOneFull_iff_isSchemeUnnormalizedPCF_of_divisorial
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hdiv : schemeBranchOneFull f =
      ⋃₀ codimOneComponentsOf (schemeBranchOneFull f)) :
    IsStarPCF (schemeBranchOneFull f) f ↔
      IsSchemeUnnormalizedPCF true k s f := by
  constructor
  · exact isSchemeUnnormalizedPCF_one_of_isStarPCF_branchOneFull k s f
  · intro hpcf
    letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
      charZero_stalk_of_field k s (genericPoint X)
    apply isStarPCF_of_isSchemeUnnormalizedPCF_of_branch_divisorial true k s f
      (schemeBranchOneFull f) (isClosed_schemeBranchOneFull f) ?_ hpcf
    simpa only [schemeUnnormalizedBranch, ↓reduceIte] using
      hdiv.trans (iUnion_schemeUnnormalizedBranchOne_eq f).symm

/-- On an integral curve in characteristic zero, the full non-étale branch
locus is exactly the image of its divisorial branch-point set. -/
theorem schemeBranchOneFull_eq_val_image_unnormalized_of_curve
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hdim : ∀ y : X, Order.coheight y ≤ 1) :
    schemeBranchOneFull f = Subtype.val '' schemeUnnormalizedBranch true f := by
  letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
    charZero_stalk_of_field k s (genericPoint X)
  have hclosed := isClosed_schemeBranchOneFull f
  have hgen := genericPoint_notMem_schemeBranchOneFull f
  ext y
  constructor
  · intro hy
    have hc : Order.coheight y = 1 :=
      coheight_eq_one_of_mem_proper_closed_of_le_one hdim hclosed hgen hy
    let D : SchemeDivisorPoint X := ⟨y, hc⟩
    have hD : D ∈ schemeUnnormalizedBranchOne f := by
      rw [schemeUnnormalizedBranchOne_eq_divisors_in_full f]
      exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    change D ∈ schemeUnnormalizedBranchOne f at hD
    rw [schemeUnnormalizedBranchOne_eq_divisors_in_full f] at hD
    exact hD (subset_closure (by simp))

/-- On a characteristic-zero curve, full `1`-PCF is equivalent to
`1^div`-PCF. This completes the `i = 1` curve case of the unlabelled
paragraph following `lem:star-pcf-closed`. -/
theorem isStarPCF_branchOneFull_iff_isSchemeUnnormalizedPCF_curve
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hdim : ∀ y : X, Order.coheight y ≤ 1) :
    IsStarPCF (schemeBranchOneFull f) f ↔
      IsSchemeUnnormalizedPCF true k s f := by
  constructor
  · exact isSchemeUnnormalizedPCF_one_of_isStarPCF_branchOneFull k s f
  · intro hpcf
    apply isStarPCF_of_isSchemeUnnormalizedPCF_curve true k s f
      (schemeBranchOneFull f) (isClosed_schemeBranchOneFull f) hdim ?_ hpcf
    exact schemeBranchOneFull_eq_val_image_unnormalized_of_curve k s f hdim

#print axioms isSchemeUnnormalizedPCF_of_isStarPCF
#print axioms isStarPCF_of_isSchemeUnnormalizedPCF_curve
#print axioms isStarPCF_of_isSchemeUnnormalizedPCF_of_branch_divisorial
#print axioms isSchemeUnnormalizedPCF_zero_of_isStarPCF_branchZeroFull
#print axioms isSchemeUnnormalizedPCF_one_of_isStarPCF_branchOneFull
#print axioms isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_of_divisorial
#print axioms isStarPCF_branchOneFull_iff_isSchemeUnnormalizedPCF_of_divisorial
#print axioms schemeBranchOneFull_eq_val_image_unnormalized_of_curve
#print axioms isStarPCF_branchOneFull_iff_isSchemeUnnormalizedPCF_curve

end Pcf.PaperP
