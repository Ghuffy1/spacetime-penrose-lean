import JSPPenrose.ExhaustionJetSmooth
import JSPPenrose.ExhaustionBulkTest

/-! Smooth dependence of the volume-weighted scalar source on the coordinate and the full jet, with the true end weights. -/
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

open Matrix CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


omit [T2Space M] in
theorem weight_smooth (q : ℝ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) (P.weight q) :=
  twoEndWeight_contMDiff P.c P.b P.geom.disjoint P.r₁ P.r₂ _ q
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    P.geom.core

omit [T2Space M] in
theorem weight_in_chart (c : SmoothCoordinateChart M) (q : ℝ)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.weight q ∘ c.chart.symm) x :=
  ((P.weight_smooth q _).comp x (c.inverse_smooth.contMDiffAt
    (c.chart.open_target.mem_nhds hx))).contDiffAt

def jetLoad (c : SmoothCoordinateChart M) (u : SpatialPoint × FixedProfileJet.Input) :=
  P.jetSource c u.1 u.2

omit [T2Space M] in
theorem jetLoad_smooth (c : SmoothCoordinateChart M) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (u : SpatialPoint × FixedProfileJet.Input) (hu : u.1 ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.jetLoad c) u := by
  let g := c.metricInCoordinates data
  let T := c.tensorInCoordinates data
  let x := Prod.fst (α:=SpatialPoint) (β:=FixedProfileJet.Input)
  let w := fun q => P.weight q ∘ c.chart.symm ∘ x
  have hw (q) : ContDiffAt ℝ (⊤:ℕ∞) (w q) u :=
    (P.weight_in_chart c q hu).comp u contDiffAt_fst
  have reg := c.metricInCoordinates_contDiffAt data hu
  have hm := (contDiffAt_tensor_inverse reg (c.metricInCoordinates_posDef data hu).det_pos.ne')
  have pos : ∀ᶠ v : SpatialPoint × FixedProfileJet.Input in 𝓝 u,
      0 ≤ v.2.2.2.1 ⬝ᵥ ((g v.1)⁻¹ *ᵥ v.2.2.2.1) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (c.chart.open_target.mem_nhds hu)] with v hv
    simpa only [star_trivial,g] using
      (c.metricInCoordinates_posDef data (show v.1 ∈ c.chart.target from hv)).inv.posSemidef.dotProduct_mulVec_nonneg v.2.2.2.1
  exact (density_fields_contDiffAt (c.volumeDensity data ∘ x) (g ∘ x)
    (fun v => (g v.1)⁻¹) (T ∘ x) Prod.snd P.n P.positive 0 P.δ P.τ P.ε P.size
    (fun v => P.κ * w 4 v) (w 4) (w (2*P.β)) P.penalty
    ((c.volumeDensity_contDiffAt data hu).comp u contDiffAt_fst) (reg.comp u contDiffAt_fst)
    (hm.comp u contDiffAt_fst) ((c.tensorInCoordinates_contDiffAt data hu).comp u contDiffAt_fst)
    contDiffAt_snd pos (contDiffAt_const.mul (hw 4)) (hw 4) (hw _) hp).2.2

end JSPPenrose.FixedProfileJet.ExhaustionData
