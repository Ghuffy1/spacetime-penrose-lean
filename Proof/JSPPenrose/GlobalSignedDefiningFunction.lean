module

public import JSPPenrose.SmoothCollarDefiningFamily
public import JSPPenrose.CollarRegionMembership
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A compact regular region with smooth interior frontier has a globally
smooth signed defining function. The function is positive outside the
region, negative in its interior, and one outside a compact set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology Classical

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem extend_local_signed_defining_function
    (region neighborhood : Set M) (hregion : IsCompact region)
    (hneighborhood : IsOpen neighborhood) (hfrontier : frontier region ⊆ neighborhood)
    (localFunction : M → ℝ)
    (hsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localFunction neighborhood)
    (hsign : ∀ point ∈ neighborhood, point ∈ region ↔ localFunction point ≤ 0)
    (hzero : ∀ point ∈ neighborhood, point ∈ frontier region ↔ localFunction point = 0)
    (hregular : ∀ point ∈ frontier region, mvfderiv (I := 𝓡∂ 3) localFunction point ≠ 0) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      (∀ point, point ∈ region ↔ function point ≤ 0) ∧
      (∀ point, point ∈ frontier region ↔ function point = 0) ∧
      (∀ point ∈ frontier region, mvfderiv (I := 𝓡∂ 3) function point ≠ 0) ∧
      ∃ compactSet : Set M, IsCompact compactSet ∧ ∀ point ∉ compactSet, function point = 1 := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hfrontierCompact : IsCompact (frontier region) :=
    hregion.of_isClosed_subset isClosed_frontier hregion.isClosed.frontier_subset
  obtain ⟨container, hcontainer, hinside, hcontainerNeighborhood⟩ :=
    exists_compact_between hfrontierCompact hneighborhood hfrontier
  obtain ⟨cutoff, hone, hcutoffZero, hcutoffBounds⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
      isClosed_frontier hinside (n := (⊤ : ℕ∞))
  obtain ⟨oneNeighborhood, honeOpen, honeContains, honeOn⟩ :=
    eventually_nhdsSet_iff_exists.mp hone
  let signFunction : M → ℝ := fun point => if point ∈ region then -1 else 1
  let function : M → ℝ := fun point =>
    cutoff point * localFunction point + (1 - cutoff point) * signFunction point
  have hlocalProduct : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun point => cutoff point * localFunction point) := by
    apply contMDiff_of_tsupport
    intro point hpoint
    have hsupport : tsupport (fun point => cutoff point * localFunction point) ⊆ container := by
      apply hcontainer.isClosed.closure_subset_iff.mpr
      intro other hother
      by_contra houtside
      exact hother (by simp only [hcutoffZero other houtside, zero_mul])
    exact cutoff.contMDiff.contMDiffAt.mul ((hsmooth point (hcontainerNeighborhood (hsupport hpoint))).contMDiffAt
      (hneighborhood.mem_nhds (hcontainerNeighborhood (hsupport hpoint))))
  have hsignSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun point => (1 - cutoff point) * signFunction point) := by
    intro point
    by_cases hpoint : point ∈ frontier region
    · apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) point from
        contMDiffAt_const).congr_of_eventuallyEq
      filter_upwards [honeOpen.mem_nhds (honeContains hpoint)] with other hother
      simp only [honeOn other hother, sub_self, zero_mul]
    · by_cases hin : point ∈ region
      · have hinterior := (mem_interior_iff_notMem_frontier hin).mpr hpoint
        have hconstant : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
            (fun other : M => (1 - cutoff other) * (-1 : ℝ)) point :=
          (contMDiffAt_const.sub cutoff.contMDiff.contMDiffAt).mul contMDiffAt_const
        apply hconstant.congr_of_eventuallyEq
        filter_upwards [isOpen_interior.mem_nhds hinterior] with other hother
        simp only [signFunction, if_pos (interior_subset hother)]
      · have hconstant : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
            (fun other : M => (1 - cutoff other) * (1 : ℝ)) point :=
          (contMDiffAt_const.sub cutoff.contMDiff.contMDiffAt).mul contMDiffAt_const
        apply hconstant.congr_of_eventuallyEq
        filter_upwards [hregion.isClosed.isOpen_compl.mem_nhds hin] with other hother
        simp only [signFunction, if_neg hother]
  have hfunctionSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function := hlocalProduct.add hsignSmooth
  have hfunctionNear (point : M) (hpoint : point ∈ frontier region) :
      function =ᶠ[𝓝 point] localFunction := by
    filter_upwards [honeOpen.mem_nhds (honeContains hpoint)] with other hother
    simp only [function, honeOn other hother, one_mul, sub_self, zero_mul, add_zero]
  have hnegative (point : M) (hin : point ∈ interior region) : function point < 0 := by
    have hregionPoint := interior_subset hin
    have hnotFrontier := (mem_interior_iff_notMem_frontier hregionPoint).mp hin
    by_cases hcontainerPoint : point ∈ container
    · have hlocalNegative : localFunction point < 0 := by
        have hle := (hsign point (hcontainerNeighborhood hcontainerPoint)).mp hregionPoint
        have hne : localFunction point ≠ 0 := fun heq =>
          hnotFrontier ((hzero point (hcontainerNeighborhood hcontainerPoint)).mpr heq)
        exact lt_of_le_of_ne hle hne
      have hcut := hcutoffBounds point
      change cutoff point * localFunction point + (1 - cutoff point) * signFunction point < 0
      rw [show signFunction point = -1 from if_pos hregionPoint]
      by_cases hcutZero : cutoff point = 0
      · simp only [hcutZero, zero_mul, sub_zero, one_mul]
        norm_num
      · have hproduct := mul_neg_of_pos_of_neg (lt_of_le_of_ne hcut.1 (Ne.symm hcutZero)) hlocalNegative
        have hremaining := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcut.2) (by norm_num : (-1 : ℝ) ≤ 0)
        linarith only [hproduct, hremaining]
    · simp only [function, hcutoffZero point hcontainerPoint, zero_mul, sub_zero, one_mul, zero_add,
        signFunction, if_pos hregionPoint]
      norm_num
  have hpositive (point : M) (hout : point ∉ region) : 0 < function point := by
    by_cases hcontainerPoint : point ∈ container
    · have hlocalPositive : 0 < localFunction point :=
        lt_of_not_ge (fun hle => hout ((hsign point (hcontainerNeighborhood hcontainerPoint)).mpr hle))
      have hcut := hcutoffBounds point
      change 0 < cutoff point * localFunction point + (1 - cutoff point) * signFunction point
      rw [show signFunction point = 1 from if_neg hout]
      by_cases hcutZero : cutoff point = 0
      · simp only [hcutZero, zero_mul, sub_zero, one_mul]
        norm_num
      · have hproduct := mul_pos (lt_of_le_of_ne hcut.1 (Ne.symm hcutZero)) hlocalPositive
        have hremaining := mul_nonneg (sub_nonneg.mpr hcut.2) (by norm_num : (0 : ℝ) ≤ 1)
        linarith only [hproduct, hremaining]
    · simp only [function, hcutoffZero point hcontainerPoint, zero_mul, sub_zero, one_mul, zero_add,
        signFunction, if_neg hout]
      norm_num
  have hfunctionZero (point : M) (hpoint : point ∈ frontier region) : function point = 0 :=
    ((hfunctionNear point hpoint).eq_of_nhds).trans ((hzero point (hfrontier hpoint)).mp hpoint)
  refine ⟨function, hfunctionSmooth, ?_, ?_, ?_, container ∪ region, hcontainer.union hregion, ?_⟩
  · intro point
    constructor
    · intro hin
      by_cases hboundary : point ∈ frontier region
      · exact (hfunctionZero point hboundary).le
      · exact (hnegative point ((mem_interior_iff_notMem_frontier hin).mpr hboundary)).le
    · intro hle
      by_contra hout
      exact (not_le.mpr (hpositive point hout)) hle
  · intro point
    constructor
    · exact hfunctionZero point
    · intro hzeroPoint
      by_contra hnotFrontier
      by_cases hin : point ∈ region
      · have hneg := hnegative point ((mem_interior_iff_notMem_frontier hin).mpr hnotFrontier)
        rw [hzeroPoint] at hneg
        exact (lt_irrefl 0) hneg
      · have hpos := hpositive point hin
        rw [hzeroPoint] at hpos
        exact (lt_irrefl 0) hpos
  · intro point hpoint
    have hderivative := (hfunctionNear point hpoint).mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))
    change mvfderiv (I := 𝓡∂ 3) function point = mvfderiv (I := 𝓡∂ 3) localFunction point at hderivative
    rw [hderivative]
    exact hregular point hpoint
  · intro point hpoint
    have hcontainerPoint : point ∉ container := fun hin => hpoint (Or.inl hin)
    have hregionPoint : point ∉ region := fun hin => hpoint (Or.inr hin)
    simp only [function, hcutoffZero point hcontainerPoint, zero_mul, sub_zero, one_mul, zero_add,
      signFunction, if_neg hregionPoint]

theorem ClosedSurface.exists_global_signed_defining_function (surface : ClosedSurface M)
    (data : SmoothInitialData M) (region : Set M) (hregion : IsCompact region)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      (∀ point, point ∈ region ↔ function point ≤ 0) ∧
      (∀ point, point ∈ surface.carrier ↔ function point = 0) ∧
      (∀ point ∈ surface.carrier, mvfderiv (I := 𝓡∂ 3) function point ≠ 0) ∧
      ∃ compactSet : Set M, IsCompact compactSet ∧ ∀ point ∉ compactSet, function point = 1 := by
  by_cases hnonempty : surface.carrier.Nonempty
  · letI : Nonempty surface.carrier := hnonempty.to_subtype
    let embedded := surface.embedded
    have hfrontierRange : frontier region = range embedded.map := by
      simpa only [embedded, surface.range_embedded] using hfrontier
    let normal := embedded.outwardUnitNormal data region hregular hfrontierRange hinterior
    obtain ⟨localFunction, hlocalSmooth, _hlocalCompact, radius, hradius, collar,
      hsource, hzero, hforward, hinverse, _hcollarInterior, hlocalRegular,
      hlevel, _hslices, _hgradient, hvelocity⟩ :=
      normal.exists_smooth_regular_defining_family hinterior (fun _ => 1) contMDiff_const (fun _ => zero_lt_one)
    have hfrontierNeighborhood : frontier region ⊆ collar.target := by
      intro point hpoint
      have hsurface : point ∈ surface.carrier := hfrontier ▸ hpoint
      have hpair : ((0 : ℝ), (⟨point, hsurface⟩ : surface.carrier)) ∈ collar.source := by
        rw [hsource]
        exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ _⟩
      have htarget := collar.map_source hpair
      simpa only [hzero, embedded, ClosedSurface.embedded] using htarget
    have hsign : ∀ point ∈ collar.target, point ∈ region ↔ localFunction point ≤ 0 := by
      intro point hpoint
      let pair := collar.symm point
      have hpair : pair ∈ collar.source := collar.map_target hpoint
      have htime : |pair.1| < radius := by
        rw [hsource] at hpair
        exact abs_lt.mpr hpair.1
      have hvalue : localFunction point = pair.1 := by
        have h := hlevel pair.1 htime pair.2
        change localFunction (collar (collar.symm point)) = pair.1 at h
        rwa [collar.right_inv hpoint] at h
      have hmembership := embedded.collar_mem_region_iff data region hregular hfrontierRange hinterior
        collar radius hradius hsource hzero (fun _ => 1) (fun _ => zero_lt_one) hvelocity hpair
      change collar (collar.symm point) ∈ region ↔ pair.1 ≤ 0 at hmembership
      rwa [collar.right_inv hpoint, ← hvalue] at hmembership
    have hzeroSet : ∀ point ∈ collar.target,
        point ∈ frontier region ↔ localFunction point = 0 := by
      intro point hpoint
      let pair := collar.symm point
      have hpair : pair ∈ collar.source := collar.map_target hpoint
      have htime : |pair.1| < radius := by
        rw [hsource] at hpair
        exact abs_lt.mpr hpair.1
      have hvalue : localFunction point = pair.1 := by
        have h := hlevel pair.1 htime pair.2
        change localFunction (collar (collar.symm point)) = pair.1 at h
        rwa [collar.right_inv hpoint] at h
      constructor
      · intro hboundary
        let original : surface.carrier := ⟨point, hfrontier ▸ hboundary⟩
        have h := hlevel 0 (by simpa using hradius) original
        simpa only [hzero, embedded, ClosedSurface.embedded] using h
      · intro hequal
        have htimeZero : pair.1 = 0 := hvalue.symm.trans hequal
        have hidentity : point = embedded.map pair.2 := by
          calc
            point = collar pair := (collar.right_inv hpoint).symm
            _ = collar (0, pair.2) := by rw [← htimeZero]
            _ = embedded.map pair.2 := hzero pair.2
        rw [hfrontierRange, hidentity]
        exact mem_range_self pair.2
    obtain ⟨function, hfunction, hsignGlobal, hzeroGlobal, hderivative, compactSet, hcompact, houtside⟩ :=
      extend_local_signed_defining_function region collar.target hregion collar.open_target
        hfrontierNeighborhood localFunction hlocalSmooth.contMDiffOn hsign hzeroSet
        (fun point hpoint => hlocalRegular point (hfrontierNeighborhood hpoint))
    refine ⟨function, hfunction, hsignGlobal, ?_, ?_, compactSet, hcompact, houtside⟩
    · intro point
      simpa only [hfrontier] using hzeroGlobal point
    · intro point hpoint
      exact hderivative point (hfrontier.symm ▸ hpoint)
  · have hempty : surface.carrier = ∅ := not_nonempty_iff_eq_empty.mp hnonempty
    have hclopen : IsClopen region := isClopen_iff_frontier_eq_empty.mpr (hfrontier.trans hempty)
    let function : M → ℝ := fun point => if point ∈ region then -1 else 1
    have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function := by
      intro point
      by_cases hpoint : point ∈ region
      · apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (-1 : ℝ)) point from
          contMDiffAt_const).congr_of_eventuallyEq
        filter_upwards [hclopen.isOpen.mem_nhds hpoint] with other hother
        exact if_pos hother
      · apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)) point from
          contMDiffAt_const).congr_of_eventuallyEq
        filter_upwards [hclopen.isClosed.isOpen_compl.mem_nhds hpoint] with other hother
        exact if_neg hother
    refine ⟨function, hsmooth, ?_, ?_, ?_, region, hregion, ?_⟩
    · intro point
      by_cases hpoint : point ∈ region <;> simp [function, hpoint]
    · intro point
      by_cases hpoint : point ∈ region <;> simp [function, hpoint, hempty]
    · intro point hpoint
      simpa only [hempty, mem_empty_iff_false] using hpoint
    · intro point hpoint
      exact if_neg hpoint

end

end JSPPenrose
