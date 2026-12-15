import JSPPenrose.BrayHalfApproximation
import JSPPenrose.FluxPolar
import JSPPenrose.ResponseChartVolume
import JSPPenrose.FluxAverage

/-! Radial testing recovers the outgoing flux from a compact Laplacian. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfFluxTestMeas : MeasurableSpace M := borel M
local instance BrayHalfFluxTestBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


open FluxCutoff PreparedHolderProblem
variable {z : SpatialPoint}

theorem kernel_eq (r d t : ℝ) : kernel r d t = deriv (Diffuse.rise r d) t := by
  have h := (Diffuse.rise_smooth r d).differentiable (by simp) t
  have he : deriv (taper r d) t = -deriv (Diffuse.rise r d) t :=
    (h.hasDerivAt.const_sub 1).deriv
  rw [kernel,he,neg_neg]

theorem partial_rise (hr : 0 < r) (ht : 0 < t) (i : SpatialIndex) (z : SpatialPoint) :
    partialDerivative i (fun y => Diffuse.rise r t ‖y‖) z = kernel r t ‖z‖ * (z i / ‖z‖) := by
  by_cases hz : z = 0
  · subst z
    have h : (fun y : SpatialPoint => Diffuse.rise r t ‖y‖) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:SpatialPoint) hr] with y hy
      exact Diffuse.rise_low ht (by simpa using (mem_ball.mp hy).le)
    simp [partialDerivative,h.fderiv_eq]
  rw [kernel_eq]
  exact partialDerivative_radialTest ((Diffuse.rise_smooth r t).differentiable (by simp)) hz i

omit [T2Space M] in
theorem pairing_flux (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hz : z ∈ c.chart.target)
    (hr : 0 < r) (ht : 0 < t) :
    c.volumeDensity D z * pairing D f (Diffuse.radialTest c r t) (c.chart.symm z) =
      kernel r t ‖z‖ * radialContraction (c.scalarFlux D f) z := by
  let v := fun y : SpatialPoint => Diffuse.rise r t ‖y‖
  have hv : DifferentiableAt ℝ v z := (rise_radial_smooth hr ht).differentiable (by simp) _
  have he : Diffuse.radialTest c r t =ᶠ[𝓝 (c.chart.symm z)] v ∘ c.chart :=
    extendEnd_source _ _ _ (c.chart.map_target hz)
  rw [pairing,mvfderiv_eq_of_eventuallyEq he]
  change Real.sqrt (c.metricInCoordinates D z).det * _ = _
  rw [← c.test_scalarFlux_pairing D _ _ hz (hf.mdifferentiable (by simp) _) hv,
    radialContraction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold v
  rw [partial_rise hr ht]
  ring

omit [T2Space M] in
theorem flux_continuous (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hz : z ∈ c.chart.target)
    (hp : 0 < ‖z‖) : ContinuousAt (radialContraction (c.scalarFlux D f)) z := by
  have h := (c.scalarFlux_contDiffAt_one D f hz (hf.contMDiffAt.of_le (by simp))).continuousAt
  exact continuousAt_radialContraction
    (fun i => (continuous_apply i).continuousAt.comp h) (norm_pos_iff.mp hp)

theorem integral_flux (D : SmoothInitialData M) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (Diffuse.radialTest c r t))
    (hs : tsupport (Diffuse.radialTest c r t) ⊆ c.chart.source)
    (hR : 0 < R) (hr : R < r) (ht : 0 < t)
    (hc : ∀ z : SpatialPoint, R < ‖z‖ → z ∈ c.chart.target) :
    (∫ x, pairing D f (Diffuse.radialTest c r t) x ∂D.volume) =
      ∫ s in Icc r (r+t), kernel r t s * coordinateSphereIntegral s
        (radialContraction (c.scalarFlux D f)) := by
  let v := Diffuse.radialTest c r t
  have hz (x) (hx : x ∉ c.chart.source) : pairing D f v x = 0 := by
    have he : v =ᶠ[𝓝 x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
    rw [pairing,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
    rfl
  have src : c.chart.symm '' c.chart.target = c.chart.source := c.chart.symm.image_source_eq_target
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← src,
    response_chart_integral c D (fun x _ => hi x) _ c.chart.open_target Subset.rfl _
      ((pairing_continuous D hf hv).comp_continuousOn c.chart.continuousOn_symm)]
  refine Eq.trans ?_ (taper_polar hR.le hr ht (fun x hx =>
    flux_continuous D hf (hc _ hx) (hR.trans hx)))
  have van (x) (hx : x ∉ c.chart.target) :
      kernel r t ‖x‖ * radialContraction (c.scalarFlux D f) x = 0 := by
    rw [kernel_out ht (fun h => hx (hc x (hr.trans_le h.1))),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van]
  exact setIntegral_congr_fun c.chart.open_target.measurableSet fun _ h =>
    pairing_flux D hf h (hR.trans hr) ht

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

