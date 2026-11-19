/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.SixLoci

/-!
# Set identities in the six-loci example

The closures of the three witness points are the three cylinders displayed
in the manuscript. This file proves set identities, beyond pairwise distinctness.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k] [CharZero k]

theorem specializes_xC_of_t_mem (x : PrimeSpectrum (Src k))
    (ht : tX k ∈ x.asIdeal) : xC k ⤳ x := by
  rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton]
  change (xC k).asIdeal ≤ x.asIdeal
  rw [kerPt_update]
  simpa using Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)

theorem specializes_xO_of_uv_mem (x : PrimeSpectrum (Src k))
    (hu : uX k ∈ x.asIdeal) (hv : vX k ∈ x.asIdeal) : xO k ⤳ x := by
  rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton]
  intro f hf
  have hsub := sub_aeval_mem k (I := x.asIdeal) (eO k) (by
    intro i
    fin_cases i
    · simp [eO]
    · simp [eO]
    · simpa [eO, uX] using hu
    · simpa [eO, vX] using hv) f
  rw [(mem_kerPt k (eO k) f).mp hf, sub_zero] at hsub
  exact hsub

/-- The unnormalized differential branch locus is exactly the union of the
cusp and cone-vertex cylinders. -/
theorem branch0_eq_closure_union :
    branch0 k = closure {pC k} ∪ closure {pO k} := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rcases support_base k x ((mem_crit0_specMap_iff x).mp hx) with ht | ⟨hu, hv⟩
    · exact Or.inl (specializes_iff_mem_closure.mp
        ((specializes_xC_of_t_mem k x ht).map (gMap k).continuous))
    · exact Or.inr (specializes_iff_mem_closure.mp
        ((specializes_xO_of_uv_mem k x hu hv).map (gMap k).continuous))
  · rw [Set.union_subset_iff]
    exact ⟨(isClosed_schemeBranchZeroFull (gMap k)).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (pC_mem_branch0 k)),
      (isClosed_schemeBranchZeroFull (gMap k)).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (pO_mem_branch0 k))⟩

/-- The normalized differential branch locus is precisely the cone-vertex
cylinder. -/
theorem branch0Nu_eq_closure :
    branch0Nu k = closure {pO k} := by
  have : Algebra.FiniteType (Base k) (Norm k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Base k) (Norm k)
  have : Module.Finite (Base k) (Norm k) := Algebra.IsIntegral.finite
  have : IsFinite (nuMap k) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  apply Set.Subset.antisymm
  · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hu, hv⟩ := support_norm k x ((mem_crit0_specMap_iff x).mp hx)
    rw [liftMap_nuMap_apply]
    exact specializes_iff_mem_closure.mp
      ((specializes_xO_of_uv_mem k x hu hv).map (gMap k).continuous)
  · have hclosed : IsClosed (branch0Nu k) :=
      (nuMap k).isClosedMap _ (isClosed_schemeBranchZeroFull (liftMap k))
    exact hclosed.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (pO_mem_branch0Nu k))

theorem specializes_xN_of_s_sub_one_mem (x : PrimeSpectrum (Src k))
    (hs : sX k - 1 ∈ x.asIdeal) : xN k ⤳ x := by
  rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton]
  change (xN k).asIdeal ≤ x.asIdeal
  rw [kerPt_update]
  simpa using Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs)

theorem specializes_xNprime_of_s_add_one_mem (x : PrimeSpectrum (Src k))
    (hs : sX k + 1 ∈ x.asIdeal) : kerPt k (eN' k) ⤳ x := by
  rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton]
  change (kerPt k (eN' k)).asIdeal ≤ x.asIdeal
  rw [kerPt_update]
  simpa using Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs)

theorem gMap_xN'_eq_pN :
    gMap k (kerPt k (eN' k)) = pN k := by
  apply PrimeSpectrum.ext
  ext b
  change aeval (eN' k) (b : Src k) = 0 ↔ aeval (eN k) (b : Src k) = 0
  rw [aeval_eN_eq_eN' k b.2]

/-- The full non-étale branch locus is the union of the cusp, node and
cone-vertex cylinders. -/
theorem branch1_eq_closure_union :
    branch1 k = closure {pC k} ∪ closure {pN k} ∪ closure {pO k} := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    haveI : x.asIdeal.IsPrime := x.isPrime
    have hnot : ¬ Algebra.IsEtaleAt (Base k) x.asIdeal := by
      change ¬ ((Examples.PaperP.AffineLociBridge.specMap (Base k) (Src k)).stalkMap x).hom.FormallyEtale at hx
      exact fun h ↦ hx
        ((Examples.PaperP.AffineLociBridge.stalk_formallyEtale_iff (Base k) (Src k) x).mpr h)
    by_cases ht : tX k ∈ x.asIdeal
    · exact Or.inl (Or.inl (specializes_iff_mem_closure.mp
        ((specializes_xC_of_t_mem k x ht).map (gMap k).continuous)))
    by_cases hs : sX k ^ 2 - 1 ∈ x.asIdeal
    · have hfactor : sX k ^ 2 - 1 =
          (sX k - 1) * (sX k + 1) := by ring
      rw [hfactor] at hs
      rcases x.isPrime.mem_or_mem hs with hs1 | hs2
      · exact Or.inl (Or.inr (specializes_iff_mem_closure.mp
          ((specializes_xN_of_s_sub_one_mem k x hs1).map (gMap k).continuous)))
      · exact Or.inl (Or.inr (by
          rw [← gMap_xN'_eq_pN k]
          exact specializes_iff_mem_closure.mp
            ((specializes_xNprime_of_s_add_one_mem k x hs2).map (gMap k).continuous)))
    by_cases hu : uX k ∈ x.asIdeal
    · by_cases hv : vX k ∈ x.asIdeal
      · exact Or.inr (specializes_iff_mem_closure.mp
          ((specializes_xO_of_uv_mem k x hu hv).map (gMap k).continuous))
      · exact False.elim (hnot (isEtaleAt_of k x ht hs (Or.inr hv)))
    · exact False.elim (hnot (isEtaleAt_of k x ht hs (Or.inl hu)))
  · rw [Set.union_subset_iff, Set.union_subset_iff]
    have hclosed := isClosed_schemeBranchOneFull (gMap k)
    exact ⟨⟨hclosed.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr
          (branch0_subset_branch1 k (pC_mem_branch0 k))),
      hclosed.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (pN_mem_branch1 k))⟩,
      hclosed.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr
          (branch0_subset_branch1 k (pO_mem_branch0 k)))⟩

theorem two_le_coheight_pO : 2 ≤ Order.coheight (pO k) := by
  haveI : (xO k).asIdeal.IsPrime := (xO k).isPrime
  have hu : uX k ∈ (xO k).asIdeal := by simp [mem_kerPt, eO, uX]
  have hv : vX k ∈ (xO k).asIdeal := by simp [mem_kerPt, eO, vX]
  calc
    2 ≤ (xO k).asIdeal.height := two_le_height_of_mem k _ hu hv
    _ = (pO k).asIdeal.height := (height_gMap k (xO k)).symm
    _ = Order.coheight (pO k) := (coheight_eq_height (pO k)).symm

theorem divisor_not_mem_closure_pO (E : SchemeDivisorPoint (Spec (.of (Base k)))) :
    E.1 ∉ closure {pO k} := by
  intro h
  have hle : (pO k).asIdeal ≤ E.1.asIdeal := by
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr
      (specializes_iff_mem_closure.mpr h)
  have hbase : (2 : ℕ∞) ≤ (pO k).asIdeal.height := by
    rw [← coheight_eq_height]
    exact two_le_coheight_pO k
  have h2 : (2 : ℕ∞) ≤ E.1.asIdeal.height :=
    hbase.trans (Ideal.height_mono hle)
  rw [← coheight_eq_height, E.2] at h2
  exact absurd h2 (by norm_num)

/-- The divisorial differential branch locus is the cusp cylinder. -/
theorem branch0Div_eq_closure :
    branch0Div k = closure {pC k} := by
  apply Set.Subset.antisymm
  · rintro y ⟨D, ⟨E, rfl, hD⟩, hy⟩
    have hE : E.1 ∈ branch0 k := hD (subset_closure rfl)
    rw [branch0_eq_closure_union] at hE
    rcases hE with hC | hO
    · exact (isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hC)) hy
    · exact False.elim ((divisor_not_mem_closure_pO k E) hO)
  · intro y hy
    have hD : closure {pC k} ⊆ branch0 k :=
      (isClosed_schemeBranchZeroFull (gMap k)).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (pC_mem_branch0 k))
    exact ⟨closure {pC k}, ⟨⟨pC k, coheight_pC k⟩, rfl, hD⟩, hy⟩

/-- The divisorial non-étale branch locus is the union of the cusp and node
cylinders. -/
theorem branch1Div_eq_closure_union :
    branch1Div k = closure {pC k} ∪ closure {pN k} := by
  apply Set.Subset.antisymm
  · rintro y ⟨D, ⟨E, rfl, hD⟩, hy⟩
    have hE : E.1 ∈ branch1 k := hD (subset_closure rfl)
    rw [branch1_eq_closure_union] at hE
    rcases hE with (hC | hN) | hO
    · exact Or.inl ((isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hC)) hy)
    · exact Or.inr ((isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hN)) hy)
    · exact False.elim ((divisor_not_mem_closure_pO k E) hO)
  · rw [Set.union_subset_iff]
    constructor
    · intro y hy
      have hD : closure {pC k} ⊆ branch1 k :=
        (isClosed_schemeBranchOneFull (gMap k)).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr
            (branch0_subset_branch1 k (pC_mem_branch0 k)))
      exact ⟨closure {pC k}, ⟨⟨pC k, coheight_pC k⟩, rfl, hD⟩, hy⟩
    · intro y hy
      have hD : closure {pN k} ⊆ branch1 k :=
        (isClosed_schemeBranchOneFull (gMap k)).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr (pN_mem_branch1 k))
      exact ⟨closure {pN k}, ⟨⟨pN k, coheight_pN k⟩, rfl, hD⟩, hy⟩

end Pcf.PaperP.SixLoci
