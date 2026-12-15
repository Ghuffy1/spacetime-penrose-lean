import JSPPenrose.PreparedSymmetricExistence

/-! The parameters held fixed when taking the radius of the physical cut to infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]

omit [T2Space M] in
theorem physical_parameter (d : SmoothInitialData M) : dataAt d 0 = d := by
  have ext (e f : SmoothInitialData M) (hg : e.metric = f.metric)
      (hk : e.secondFundamentalForm = f.secondFundamentalForm) : e = f := by
    cases e
    cases f
    cases hg
    cases hk
    rfl
  refine ext (dataAt d 0) d rfl ?_
  funext x
  rw [dataAt_tensor,tensorFactor_zero]
  ext v w
  change 1 * d.secondFundamentalForm x v w = _
  exact one_mul _

structure ExhaustionData (data : SmoothInitialData M) where
  c : SmoothCoordinateChart M
  b : SmoothCoordinateChart M
  r₁ : ℝ
  r₂ : ℝ
  rate : ℝ
  geom : PreparedHeightGeometry data c b r₁ r₂ rate
  β : ℝ
  hβ : 0 < β
  κ : ℝ
  hκ : 0 < κ
  n : ℝ
  hn : 4 ≤ n
  δ : ℝ
  hδ : δ ∈ Ioc (0:ℝ) (1/8)
  τ : ℝ
  hτ : 0 < τ
  ε : ℝ
  hε : 0 < ε
  size : ℝ
  nonneg : 0 ≤ size
  penalty : ℝ → ℝ
  pen : Continuous penalty
  range : ∀ t, penalty t ∈ Icc (0:ℝ) 1
  off : ∀ t, 1 ≤ t → penalty t = 0

omit [T2Space M] in
theorem global_trace_bound (d : SmoothInitialData M)
    (support : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, d.secondFundamentalForm x = 0) :
    ∃ C ≥ (0:ℝ), ∀ x, |d.intrinsicTrace d.secondFundamentalForm x| ≤ C := by
  obtain ⟨K,hK,h⟩ := support
  have tr : Continuous (d.intrinsicTrace d.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ => (d.intrinsicTrace_smoothAt d.tensor_smooth.contMDiffAt).continuousAt
  obtain ⟨B,bd⟩ := hK.exists_bound_of_continuousOn tr.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ K
  · rw [← Real.norm_eq_abs]
    exact (bd _ hx).trans (le_max_left _ _)
  have z : d.intrinsicTrace d.secondFundamentalForm x = 0 := by
    unfold SmoothInitialData.intrinsicTrace
    rw [h _ hx]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨d.metric.toRiemannianMetric⟩
    rw [MetricContraction.trace_eq_sum _ (stdOrthonormalBasis ℝ (SpatialTangent x))]
    simp
  rw [z,abs_zero]
  exact le_max_right _ _

end JSPPenrose.FixedProfileJet
