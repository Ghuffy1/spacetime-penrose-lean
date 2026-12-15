import JSPPenrose.ExhaustionDeformationSystem
import JSPPenrose.PenaltyRates
import JSPPenrose.TraceContact

/-! Identification of the coordinate trace equation and its lapse. The height floor controls the ratio uniformly. -/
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


open Deformation

theorem LocalLimit.trace_at (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    TraceAt (c.metricInCoordinates data) (c.tensorInCoordinates data)
      (G.F ∘ c.chart.symm) (G.Z ∘ c.chart.symm) P.n P.τ P.positive y := by
  exact ⟨c.scalar_contDiffAt_of_contMDiffAt_two G.F hy (G.first_equation.1 _),
    c.metricInCoordinates_posDef data hy,G.system_trace c hy⟩

def LocalLimit.ratio (G : P.LocalLimit) (p : M) : ℝ :=
  P.τ / profileLapse P.n (P.height G.F G.Z p)

theorem LocalLimit.chart_ratio (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    P.τ / firstLapse (c.metricInCoordinates data) (G.F ∘ c.chart.symm)
        (G.Z ∘ c.chart.symm) P.n P.positive y = G.ratio (c.chart.symm y) := by
  have he := G.system_height c hy
  exact congrArg (fun t => P.τ / profileLapse P.n t) he

theorem LocalLimit.ratio_bounds (G : P.LocalLimit) {p : M}
    (h : -P.ε ≤ P.height G.F G.Z p) :
    G.ratio p ∈ Icc 0 (P.τ / Real.exp (-(P.ε*P.n))) := by
  have hl := profileLapse_monotone P.positive.le h
  rw [profileLapse_of_nonpos P.positive.le (neg_nonpos.mpr P.hε.le),mul_neg,mul_comm P.n] at hl
  exact ⟨(div_pos P.hτ (profileLapse_pos _ _)).le,
    div_le_div_of_nonneg_left P.hτ.le (Real.exp_pos _) hl⟩

theorem ratio_zero {Q : ℕ → ExhaustionData data} (G : ∀ i, (Q i).LocalLimit)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ i, (Q i).ε = ε)
    (ht : ∀ i, (Q i).τ = capillarity ε (Q i).n)
    (hn : Tendsto (fun i => (Q i).n) atTop atTop)
    (hf : ∀ i p, -ε ≤ (Q i).height (G i).F (G i).Z p)
    (p : ℕ → M) : Tendsto (fun i => (G i).ratio (p i)) atTop (𝓝 0) := by
  have hb (i : ℕ) := (G i).ratio_bounds (p:=p i) (by rw [he]; exact hf i _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((capillarity_ratio_zero hε).comp hn) (fun i => (hb i).1) ?_
  intro i
  simpa only [ht,he,Function.comp_apply] using (hb i).2

end JSPPenrose.FixedProfileJet.ExhaustionData
