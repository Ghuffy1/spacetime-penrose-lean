module

public import JSPPenrose.HalfSpaceExtrema

/-!
Every relative neighborhood of a point on the model boundary contains
a closed ball tangent to the boundary. Its open ball is entirely in
the interior half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryModel

noncomputable section

open Filter Manifold Metric Set
open scoped Topology

def tangentBallCenter (point : SpatialPoint) (radius : ℝ) : SpatialPoint :=
  point + radius • spatialDirection 0

theorem tangentBallCenter_height {point : SpatialPoint} (hpoint : point 0 = 0)
    (radius : ℝ) : tangentBallCenter point radius 0 = radius := by
  simp [tangentBallCenter, spatialDirection, hpoint]

theorem tangentBallCenter_dist (point : SpatialPoint) {radius : ℝ}
    (hradius : 0 ≤ radius) : dist point (tangentBallCenter point radius) = radius := by
  simp [tangentBallCenter, dist_eq_norm, norm_smul, spatialDirection,
    Real.norm_eq_abs, abs_of_nonneg hradius]

theorem tangent_closedBall_subset_halfSpace {point : SpatialPoint} (hpoint : point 0 = 0)
    (radius : ℝ) : closedBall (tangentBallCenter point radius) radius ⊆ range (𝓡∂ 3) := by
  intro other hother
  have hcoordinate := PiLp.norm_apply_le (other - tangentBallCenter point radius) 0
  have hdistance := mem_closedBall.mp hother
  rw [dist_eq_norm] at hdistance
  have hheight : |other 0 - radius| ≤ radius := by
    simpa only [PiLp.sub_apply, tangentBallCenter_height hpoint, Real.norm_eq_abs] using
      hcoordinate.trans hdistance
  have hnonneg : 0 ≤ other 0 := by
    have := (abs_le.mp hheight).1
    linarith
  have hrange : range (𝓡∂ 3) = {coordinate : SpatialPoint | 0 ≤ coordinate 0} :=
    range_euclideanHalfSpace 3
  rwa [hrange]

theorem tangent_ball_subset_interior {point : SpatialPoint} (hpoint : point 0 = 0)
    (radius : ℝ) : ball (tangentBallCenter point radius) radius ⊆ interior (range (𝓡∂ 3)) := by
  intro other hother
  have hcoordinate := PiLp.norm_apply_le (other - tangentBallCenter point radius) 0
  have hdistance := mem_ball.mp hother
  rw [dist_eq_norm] at hdistance
  have hheight : |other 0 - radius| < radius := by
    simpa only [PiLp.sub_apply, tangentBallCenter_height hpoint, Real.norm_eq_abs] using
      hcoordinate.trans_lt hdistance
  have hpositive : 0 < other 0 := by
    have := (abs_lt.mp hheight).1
    linarith
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hpositive

theorem exists_tangent_ball {region : Set SpatialPoint} {point : SpatialPoint}
    (hpoint : point 0 = 0) (hregion : region ∈ 𝓝[range (𝓡∂ 3)] point) :
    ∃ radius > 0, closedBall (tangentBallCenter point radius) radius ⊆ region ∧
      ball (tangentBallCenter point radius) radius ⊆ interior (range (𝓡∂ 3)) ∧
      dist point (tangentBallCenter point radius) = radius := by
  obtain ⟨distance, hpositive, hsubset⟩ := Metric.mem_nhdsWithin_iff.mp hregion
  refine ⟨distance / 3, by positivity, ?_, tangent_ball_subset_interior hpoint _,
    tangentBallCenter_dist point (by positivity)⟩
  intro other hother
  apply hsubset
  refine ⟨?_, tangent_closedBall_subset_halfSpace hpoint _ hother⟩
  apply mem_ball.mpr
  have htriangle := dist_triangle other (tangentBallCenter point (distance / 3)) point
  have hcenter : dist (tangentBallCenter point (distance / 3)) point = distance / 3 := by
    rw [dist_comm]
    exact tangentBallCenter_dist point (by positivity)
  have hbound := mem_closedBall.mp hother
  rw [hcenter] at htriangle
  linarith

end

end JSPPenrose.BoundaryModel
