import JSPPenrose.SupportOuterRadius
import JSPPenrose.SupportRadialExpansion

/-! Large coordinate spheres give regular barriers on each end with either sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


omit [T2Space M] in
theorem outer_leaf (P : ExhaustionData data) {e : SmoothCoordinateChart M} {p : M} {s k r d : ℝ}
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hp : p ∈ e.chart.source)
    (hr : 0 < r) (hR : r ≤ P.outerRadius p) (hd : 0 < d) (hk : k ≤ 0)
    (ht : e.tensorInCoordinates data (e.chart p) = 0)
    (ha : radialCondition d (e.metricInCoordinates data) (e.chart p)) :
    ∃ f : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
      k < data.levelMeanCurvature f p + s * data.levelTensorTrace f p ∧
        ∀ᶠ q in 𝓝 p, (q ∈ (interior (P.cut r))ᶜ → P.outerRadius q ≤ P.outerRadius p) → f q ≤ f p := by
  have hy := e.chart.map_source hp
  have hpos : 0 < ‖e.chart p‖ := (hr.trans_le hR).trans_eq (outerRadius_eq he hp)
  let φ := fun z => -radial d z
  have hv : grad φ (e.chart p) ≠ 0 := by
    unfold φ
    rw [dual_grad_neg]
    exact neg_ne_zero.mpr (grad_radial_ne hd hpos)
  have h := intrinsic_chart_leaf data s hy (radial_smooth d hpos).neg hv
  dsimp only at h
  rw [e.chart.left_inv hp] at h
  refine ⟨φ ∘ e.chart,h.1,h.2.1,hk.trans_lt ?_,?_⟩
  · rw [h.2.2]
    exact positive_radial_expansion hd hpos (e.metricInCoordinates_posDef data hy) ha ht s
  · have hn := (e.chart.continuousAt hp).norm.eventually_const_lt hpos
    filter_upwards [hn,e.chart.open_source.mem_nhds hp] with q hq hq' hc
    have hle : P.outerRadius q ≤ P.outerRadius p := by
      by_cases hq'' : q ∈ interior (P.cut r)
      · have hmem : q ∈ P.c.chart.source ∪ P.b.chart.source := by
          rcases mem_insert_iff.mp he with rfl|h
          · exact Or.inl hq'
          · rw [mem_singleton_iff] at h
            exact Or.inr (h ▸ hq')
        exact (outerRadius_le (interior_subset hq'') hmem).trans hR
      exact hc hq''
    rw [outerRadius_eq he hq',outerRadius_eq he hp] at hle
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hq hle (neg_nonpos.mpr hd.le))

end JSPPenrose.FixedProfileJet.ExhaustionData
