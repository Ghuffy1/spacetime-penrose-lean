module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A continuous family of scalar derivatives that is negative on a compact
zero slice stays negative on a common time strip. The resulting scalar
functions are strictly below zero for every positive time in that strip.
-/

@[expose] public section

namespace JSPPenrose

open Filter Set Topology
open scoped Topology

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

theorem exists_uniform_negative_interval (function derivative : ℝ × S → ℝ)
    (radius : ℝ) (hradius : 0 < radius)
    (hderivativeContinuous : ∀ point : S, ContinuousAt derivative (0, point))
    (hderivative : ∀ parameter, |parameter| < radius → ∀ point,
      HasDerivAt (fun time => function (time, point)) (derivative (parameter, point)) parameter)
    (hzero : ∀ point, function (0, point) = 0)
    (hnegative : ∀ point, derivative (0, point) < 0) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      ∀ parameter, 0 < parameter → parameter < innerRadius → ∀ point, function (parameter, point) < 0 := by
  have hnear : ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ point : S, derivative (parameter, point) < 0 := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun parameter point => derivative (parameter, point) < 0)
      (fun point _ => (hderivativeContinuous point).eventually (gt_mem_nhds (hnegative point)))
    simpa only [mem_univ, forall_const] using h
  obtain ⟨smallRadius, hsmallRadius, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let innerRadius := min radius smallRadius
  have hinner : 0 < innerRadius := lt_min hradius hsmallRadius
  refine ⟨innerRadius, hinner, min_le_left _ _, ?_⟩
  intro parameter hparameter hsmall point
  have hanti : StrictAntiOn (fun time => function (time, point)) (Icc 0 parameter) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro time htime
      have hbound : |time| < radius := by
        rw [abs_of_nonneg htime.1]
        exact lt_of_le_of_lt htime.2 (hsmall.trans_le (min_le_left _ _))
      exact (hderivative time hbound point).continuousAt.continuousWithinAt
    · intro time htime
      have htimeRange : time ∈ Ioo 0 parameter := by simpa only [interior_Icc] using htime
      have hbound : |time| < radius := by
        rw [abs_of_pos htimeRange.1]
        exact htimeRange.2.trans (hsmall.trans_le (min_le_left _ _))
      rw [(hderivative time hbound point).deriv]
      exact hball (by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htimeRange.1] using
          htimeRange.2.trans (hsmall.trans_le (min_le_right _ _))) point
  have hstrict := hanti ⟨le_rfl, hparameter.le⟩ ⟨hparameter.le, le_rfl⟩ hparameter
  change function (parameter, point) < function (0, point) at hstrict
  rwa [hzero point] at hstrict

end JSPPenrose
