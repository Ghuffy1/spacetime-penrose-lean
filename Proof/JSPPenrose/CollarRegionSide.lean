module

public import JSPPenrose.NormalCurveDerivative
public import JSPPenrose.SurfaceEndDirection

/-!
A positive-speed collar based on the canonical outward normal lies on
the complementary side for positive time and inside the original
regular region for negative time. The sign is obtained from the actual
local outward defining function and propagated along the collar paths.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

open Filter Set Topology
open scoped Topology

theorem eventually_neg_of_hasDerivAt_pos {function : ℝ → ℝ} {derivative : ℝ}
    (hderivative : HasDerivAt function derivative 0) (hzero : function 0 = 0)
    (hpositive : 0 < derivative) :
    ∀ᶠ parameter in 𝓝[<] (0 : ℝ), function parameter < 0 := by
  have hslope : Tendsto (fun parameter => parameter⁻¹ * function parameter)
      (𝓝[<] (0 : ℝ)) (𝓝 derivative) := by
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      hderivative.tendsto_slope_zero_left
  filter_upwards [hslope.eventually (isOpen_Ioi.mem_nhds hpositive),
    self_mem_nhdsWithin] with parameter hslope hparameter
  have hparameterNegative : parameter < 0 := hparameter
  have hnegative : parameter * (parameter⁻¹ * function parameter) < 0 :=
    mul_neg_of_neg_of_pos hparameterNegative hslope
  simpa only [← mul_assoc, mul_inv_cancel₀ hparameterNegative.ne, one_mul] using hnegative

namespace EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem collar_positive_side (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) (hradius : 0 < radius)
    (hsource : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S))
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (speed : S → ℝ) (hpositive : ∀ point, 0 < speed point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)))
    (point : S) : ∀ parameter, 0 < parameter → parameter < radius →
      collar (parameter, point) ∈ regionᶜ := by
  let curve : ℝ → M := fun parameter => collar (parameter, point)
  have hclosed : IsClosed region := hregular ▸ (isClosed_closure : IsClosed (closure (interior region)))
  have hcurveContinuous : ContinuousOn curve (Ioo (-radius) radius) := by
    intro parameter hparameter
    have hpair : (parameter, point) ∈ collar.source := by
      rw [hsource]
      exact ⟨hparameter, mem_univ point⟩
    have hpairContinuous : ContinuousAt (fun time : ℝ => (time, point)) parameter :=
      continuousAt_id.prodMk continuousAt_const
    have hcomposition : ContinuousAt (fun time : ℝ => collar (time, point)) parameter :=
      ContinuousAt.comp' (f := fun time : ℝ => (time, point))
        (g := collar) (x := parameter) (collar.continuousAt hpair) hpairContinuous
    exact hcomposition.continuousWithinAt
  have havoids : ∀ parameter, parameter ≠ 0 → |parameter| < radius →
      curve parameter ∉ range surface.map := by
    intro parameter hnonzero hparameter
    rintro ⟨other, hequal⟩
    have hfirst : (parameter, point) ∈ collar.source := by
      rw [hsource]; exact ⟨abs_lt.mp hparameter, mem_univ point⟩
    have hsecond : ((0 : ℝ), other) ∈ collar.source := by
      rw [hsource]; exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ other⟩
    have heq := collar.injOn hfirst hsecond (hequal.symm.trans (hzero other).symm)
    exact hnonzero (congrArg Prod.fst heq)
  let defining := surface.outwardDefiningFunction region hregular hfrontier hinterior point
  have hdefining := surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point
  have hdefiningPoint := hdefining.self_of_nhds
  have hderivative := hasDerivAt_scalar_on_curve defining curve 0
    (by simp only [curve, hzero]; exact hdefiningPoint.1.mdifferentiableAt (by simp))
    (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)
    (hvelocity point)
  have hrate : 0 < mvfderiv (I := 𝓡∂ 3) defining (curve 0)
      (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point) := by
    simp only [curve, map_smul, smul_eq_mul]
    rw [hzero point]
    simpa only [defining] using! mul_pos (hpositive point)
      (surface.outwardUnitNormal_derivative_pos data region hregular hfrontier hinterior point hdefining)
  have hvalueZero : (defining ∘ curve) 0 = 0 := by
    change defining (curve 0) = 0
    simp only [curve, hzero]
    exact hdefiningPoint.2.2.2.mp (mem_range_self point)
  have hnearPositive := eventually_pos_of_hasDerivAt_pos hderivative hvalueZero hrate
  have hnearDefining : ∀ᶠ parameter in 𝓝[>] (0 : ℝ),
      curve parameter ∈ region ↔ defining (curve parameter) ≤ 0 := by
    have hcontinuous : ContinuousAt curve 0 := (hvelocity point).continuousAt
    have hproperties : ∀ᶠ ambient in 𝓝 (curve 0),
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ defining ambient ∧
        mvfderiv (I := 𝓡∂ 3) defining ambient ≠ 0 ∧
        (ambient ∈ region ↔ defining ambient ≤ 0) ∧
        (ambient ∈ range surface.map ↔ defining ambient = 0) := by
      rw [show curve 0 = surface.map point from hzero point]
      exact hdefining
    have h := hcontinuous.eventually hproperties
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hproperty => hproperty.2.2.1
  have hnearOutside : ∀ᶠ parameter in 𝓝[>] (0 : ℝ), curve parameter ∈ regionᶜ := by
    filter_upwards [hnearPositive, hnearDefining] with parameter hpos hside
    exact fun hin => hpos.not_ge (hside.mp hin)
  have hcross := (hnearOutside.and (Ioo_mem_nhdsGT hradius)).exists
  obtain ⟨small, hsmallOutside, hsmallRange⟩ := hcross
  have hconnected : IsPreconnected (curve '' Ioo 0 radius) :=
    isPreconnected_Ioo.image curve (hcurveContinuous.mono (by
      intro parameter hparameter
      exact ⟨lt_trans (neg_lt_zero.mpr hradius) hparameter.1, hparameter.2⟩))
  have hcover : curve '' Ioo 0 radius ⊆ interior region ∪ regionᶜ := by
    rintro _ ⟨parameter, hparameter, rfl⟩
    by_cases hin : curve parameter ∈ region
    · left
      apply (mem_interior_iff_notMem_frontier hin).mpr
      rw [hfrontier]
      exact havoids parameter hparameter.1.ne' (abs_lt.mpr
        ⟨lt_trans (neg_lt_zero.mpr hradius) hparameter.1, hparameter.2⟩)
    · exact Or.inr hin
  have hall : curve '' Ioo 0 radius ⊆ regionᶜ := hconnected.subset_right_of_subset_union
    isOpen_interior hclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    hcover ⟨curve small, ⟨small, hsmallRange, rfl⟩, hsmallOutside⟩
  intro parameter hparameter hbound
  exact hall ⟨parameter, ⟨hparameter, hbound⟩, rfl⟩


theorem collar_negative_side (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) (hradius : 0 < radius)
    (hsource : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S))
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (speed : S → ℝ) (hpositive : ∀ point, 0 < speed point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)))
    (point : S) : ∀ parameter, -radius < parameter → parameter < 0 →
      collar (parameter, point) ∈ interior region := by
  let curve : ℝ → M := fun parameter => collar (parameter, point)
  have hclosed : IsClosed region := hregular ▸ (isClosed_closure : IsClosed (closure (interior region)))
  have hcurveContinuous : ContinuousOn curve (Ioo (-radius) radius) := by
    intro parameter hparameter
    have hpair : (parameter, point) ∈ collar.source := by
      rw [hsource]
      exact ⟨hparameter, mem_univ point⟩
    have hpairContinuous : ContinuousAt (fun time : ℝ => (time, point)) parameter :=
      continuousAt_id.prodMk continuousAt_const
    have hcomposition : ContinuousAt (fun time : ℝ => collar (time, point)) parameter :=
      ContinuousAt.comp' (f := fun time : ℝ => (time, point))
        (g := collar) (x := parameter) (collar.continuousAt hpair) hpairContinuous
    exact hcomposition.continuousWithinAt
  have havoids : ∀ parameter, parameter ≠ 0 → |parameter| < radius →
      curve parameter ∉ range surface.map := by
    intro parameter hnonzero hparameter
    rintro ⟨other, hequal⟩
    have hfirst : (parameter, point) ∈ collar.source := by
      rw [hsource]; exact ⟨abs_lt.mp hparameter, mem_univ point⟩
    have hsecond : ((0 : ℝ), other) ∈ collar.source := by
      rw [hsource]; exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ other⟩
    have heq := collar.injOn hfirst hsecond (hequal.symm.trans (hzero other).symm)
    exact hnonzero (congrArg Prod.fst heq)
  let defining := surface.outwardDefiningFunction region hregular hfrontier hinterior point
  have hdefining := surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point
  have hdefiningPoint := hdefining.self_of_nhds
  have hderivative := hasDerivAt_scalar_on_curve defining curve 0
    (by simp only [curve, hzero]; exact hdefiningPoint.1.mdifferentiableAt (by simp))
    (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)
    (hvelocity point)
  have hrate : 0 < mvfderiv (I := 𝓡∂ 3) defining (curve 0)
      (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point) := by
    simp only [curve, map_smul, smul_eq_mul]
    rw [hzero point]
    simpa only [defining] using! mul_pos (hpositive point)
      (surface.outwardUnitNormal_derivative_pos data region hregular hfrontier hinterior point hdefining)
  have hvalueZero : (defining ∘ curve) 0 = 0 := by
    change defining (curve 0) = 0
    simp only [curve, hzero]
    exact hdefiningPoint.2.2.2.mp (mem_range_self point)
  have hnearNegative := eventually_neg_of_hasDerivAt_pos hderivative hvalueZero hrate
  have hnearDefining : ∀ᶠ parameter in 𝓝[<] (0 : ℝ),
      curve parameter ∈ region ↔ defining (curve parameter) ≤ 0 := by
    have hcontinuous : ContinuousAt curve 0 := (hvelocity point).continuousAt
    have hproperties : ∀ᶠ ambient in 𝓝 (curve 0),
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ defining ambient ∧
        mvfderiv (I := 𝓡∂ 3) defining ambient ≠ 0 ∧
        (ambient ∈ region ↔ defining ambient ≤ 0) ∧
        (ambient ∈ range surface.map ↔ defining ambient = 0) := by
      rw [show curve 0 = surface.map point from hzero point]
      exact hdefining
    have h := hcontinuous.eventually hproperties
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hproperty => hproperty.2.2.1
  have hnearInside : ∀ᶠ parameter in 𝓝[<] (0 : ℝ), curve parameter ∈ region := by
    filter_upwards [hnearNegative, hnearDefining] with parameter hneg hside
    exact hside.mpr hneg.le
  have hcross := (hnearInside.and (Ioo_mem_nhdsLT (neg_lt_zero.mpr hradius))).exists
  obtain ⟨small, hsmallInside, hsmallRange⟩ := hcross
  have hconnected : IsPreconnected (curve '' Ioo (-radius) 0) :=
    isPreconnected_Ioo.image curve (hcurveContinuous.mono (by
      intro parameter hparameter
      exact ⟨hparameter.1, hparameter.2.trans hradius⟩))
  have hcover : curve '' Ioo (-radius) 0 ⊆ interior region ∪ regionᶜ := by
    rintro _ ⟨parameter, hparameter, rfl⟩
    by_cases hin : curve parameter ∈ region
    · left
      apply (mem_interior_iff_notMem_frontier hin).mpr
      rw [hfrontier]
      exact havoids parameter hparameter.2.ne (abs_lt.mpr
        ⟨hparameter.1, hparameter.2.trans hradius⟩)
    · exact Or.inr hin
  have hsmallInterior : curve small ∈ interior region := by
    apply (mem_interior_iff_notMem_frontier hsmallInside).mpr
    rw [hfrontier]
    exact havoids small hsmallRange.2.ne (abs_lt.mpr ⟨hsmallRange.1, hsmallRange.2.trans hradius⟩)
  have hall : curve '' Ioo (-radius) 0 ⊆ interior region := hconnected.subset_left_of_subset_union
    isOpen_interior hclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    hcover ⟨curve small, ⟨small, hsmallRange, rfl⟩, hsmallInterior⟩
  intro parameter hparameter hbound
  exact hall ⟨parameter, ⟨hparameter, hbound⟩, rfl⟩

end

end EmbeddedSurface

end JSPPenrose
