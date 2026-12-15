import JSPPenrose.AMOuterExistence
import JSPPenrose.AMOuterSlopeChart
import JSPPenrose.AMOuterSlopeAngle

/-! A local Hessian bound and uniform control of height variation near moderate slopes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}
open Curvature

open Metric
variable [T2Space M] [SigmaCompactSpace M] {s : Set M} {L N : ℝ}

def Moderate (D : SmoothInitialData M) (u : M → ℝ) (L K : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, DerivBound D u p K ∧
    (D.jangWeight u p ≤ L → ∀ q ∈ U, |u q - u p| ≤ 1)

theorem local_moderate (D : SmoothInitialData M) (N : ℝ)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hp : p ∈ interior s) (hL : 0 < L) :
    ∃ (U : Set M), IsOpen U ∧ p ∈ U ∧ ∃ δ > (0:ℝ), ∃ K : ℝ,
      ∀ (u : M → ℝ) (ν m : ℝ), Viscous D s N u ν m → ν ≤ m ^ 5 → m ≤ δ →
        Moderate D u L K U := by
  obtain ⟨c,x,δ,K,he,hn,hδ,hK,hball,hest⟩ := local_control D N hi hp
  have hx := (hball x (mem_closedBall_self (by positivity))).1
  obtain ⟨C,hC⟩ := controlled D hx
  obtain ⟨R,hR,hR'⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((hC.and (diagonal hx hn)).and (isOpen_ball.mem_nhds (mem_ball_self hδ : x ∈ ball x δ)))
  let k := K + 1
  have hk : 0 < k := by unfold k; positivity
  let r := min R (1 / (12 * L * k))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 2 * r * k ≤ 1 / (6 * L) := by
    have h := (le_div_iff₀ (show 0 < 12 * L * k by positivity)).mp
      (show r ≤ 1 / (12 * L * k) from min_le_right _ _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  have hr2 : 2 * r * (6 * L) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 12 * L * k by positivity)).mp
      (show r ≤ 1 / (12 * L * k) from min_le_right _ _)
    unfold k at h
    linarith only [h,show 0 ≤ r * L * K by positivity]
  let U := c.chart.source ∩ c.chart ⁻¹' ball x r
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact inter_mem (c.chart.open_source.mem_nhds hy.1)
      ((c.chart.continuousAt hy.1).preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have hpU : p ∈ U := by
    rw [← he]
    exact ⟨c.chart.map_target hx,show c.chart (c.chart.symm x) ∈ ball x r by
      rw [c.chart.right_inv hx]; exact mem_ball_self hr⟩
  have hr' : ball x r ⊆ ball x R := ball_subset_ball (min_le_left _ _)
  have htarget {z : SpatialPoint} (hz : z ∈ ball x r) : z ∈ c.chart.target :=
    (hball z (closedBall_subset_closedBall (by linarith only [hδ] : δ ≤ 2 * δ)
      (ball_subset_closedBall (hR' (hr' hz)).2))).1
  refine ⟨U,hU,hpU,δ,hδ,derivativeCost C k,?_⟩
  intro u ν m h hv hm q hq
  have hreg (z : SpatialPoint) (hz : z ∈ ball x r) := scalar_germ (htarget hz) h.reg
  have hs (z : SpatialPoint) (hz : z ∈ ball x r) : size (u ∘ c.chart.symm) z ≤ k ^ 2 := by
    apply (hest u ν m h hv hm z (hR' (hr' hz)).2).trans
    unfold k
    nlinarith only [hK]
  have ht := hR' (hr' hq.2)
  have hz := htarget hq.2
  have he' := c.chart.left_inv hq.1
  constructor
  · have ha := controlled_deriv hz ht.1.2 ht.1.1 h.reg hk.le (hs _ hq.2)
    rwa [he'] at ha
  · intro hw y hy
    have hm' := coordinate_slope hz ht.1.2 h.reg zero_le_one
    rw [he',one_mul] at hm'
    have hc : 1 / (3 * L) ≤ verticalCos (u ∘ c.chart.symm) (c.chart q) := by
      have hle := hm'.trans (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 3))
      rw [div_le_iff₀ (cosine_pos _)] at hle
      rw [verticalCos,div_le_iff₀ (by positivity),mul_comm]
      exact hle
    have hi' := moderate_oscillation hk hL hreg hs hr1 hr2 hq.2 hc hy.2
    simpa only [Function.comp_apply,he',c.chart.left_inv hy.1] using hi'

end JSPPenrose.AMOuter.Chart
