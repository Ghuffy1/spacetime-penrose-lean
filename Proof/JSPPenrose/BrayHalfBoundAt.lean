import JSPPenrose.BrayHalfObstacle
import JSPPenrose.BrayHalfLowerTest
import JSPPenrose.SupportPointwise
import JSPPenrose.SupportChartLeaf

/-! The weighted-area argument in the physical metric gives the same signed
support tests used to define the maximal region. No connectedness is needed. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet.ExhaustionData FixedProfileJet.Exterior
variable {p : M} {y : SpatialPoint} {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ}

theorem extend_chart [SigmaCompactSpace M] (hp : p ∈ c.chart.source)
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F ∧ F =ᶠ[𝓝 p] φ ∘ c.chart := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hk,hsub⟩ := exists_compact_subset c.chart.open_source hp
  obtain ⟨ρ,hρ,_,hsupp,he⟩ := bump hK hk
  refine ⟨fun x => ρ x * φ (c.chart x),?_,?_⟩
  · intro x
    by_cases hx : x ∈ c.chart.source
    · exact (hρ x).mul (hφ.contMDiff.contMDiffAt.comp x
        (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hx)))
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
      contMDiffAt_const).congr_of_eventuallyEq
    have hn : x ∉ tsupport ρ := fun hs => hx (hsub (hsupp hs))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
    rw [show ρ z = 0 from hz,zero_mul]
  filter_upwards [he] with x hx
  rw [hx,one_mul]
  rfl

omit [T2Space M] in
theorem time_symmetric_trace (hz : ∀ x, D.secondFundamentalForm x = 0) (f : M → ℝ) (p : M) :
    D.levelTensorTrace f p = 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  rw [SmoothInitialData.levelTensorTrace,D.intrinsicTrace_eq_sum _ _
    (stdOrthonormalBasis ℝ (SpatialTangent p)),hz p]
  simp

omit [T2Space M] in
theorem mean_germ (D : SmoothInitialData M) (he : F =ᶠ[𝓝 p] f)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p) :
    D.levelMeanCurvature F p = D.levelMeanCurvature f p := by
  unfold SmoothInitialData.levelMeanCurvature SmoothInitialData.unitGradient
  rw [D.laplacian_eq_of_eventuallyEq he hf,D.hessianTensor_eq_of_eventuallyEq he hf,
    D.gradient_eq_of_eventuallyEq he]

theorem smooth_chart_test [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (s : ℝ) (hy : y ∈ c.chart.target) (ho : Ω ∈ 𝓝 (c.chart.symm y))
    (hp : c.chart.symm y ∈ residual D Ω (fun _ => 1))
    (hφ : ContDiff ℝ ∞ φ) (hv : grad φ y ≠ 0) (h0 : φ y = 0)
    (hsep : ∀ᶠ z in 𝓝 y, c.chart.symm z ∈ residual D Ω (fun _ => 1) → z ≠ y → φ z < 0) :
    chartExpansion D c s φ y ≤ 0 := by
  let p := c.chart.symm y
  have hc : p ∈ c.chart.source := c.chart.map_target hy
  obtain ⟨F,hF,he⟩ := extend_chart hc hφ
  obtain ⟨hf,hr,hh⟩ := intrinsic_chart_leaf D s hy (hφ.contDiffAt.of_le (by simp)) hv
  have hsep' : ∀ᶠ x in 𝓝 p, x ∈ residual D Ω (fun _ => 1) → x ≠ p → F x < 0 := by
    have ht : Tendsto c.chart (𝓝 p) (𝓝 y) := by
      simpa only [p,c.chart.right_inv hy] using (c.chart.continuousAt hc).tendsto
    filter_upwards [he,c.chart.open_source.mem_nhds hc,ht.eventually hsep] with x hx he' hs h hx'
    rw [hx,Function.comp_apply]
    apply hs
    · rwa [c.chart.left_inv he']
    exact fun hxy => hx' ((c.chart.left_inv he').symm.trans (congrArg c.chart.symm hxy))
  have hF0 : F p = 0 := by rw [he.eq_of_nhds,Function.comp_apply,show c.chart p = y from
    c.chart.right_inv hy,h0]
  have hFr : mvfderiv (I:=𝓡∂ 3) F p ≠ 0 :=
    (mvfderiv_eq_of_eventuallyEq he).trans_ne hr
  rw [← hh,time_symmetric_trace hz,mul_zero,add_zero,← mean_germ D he hf]
  exact smooth_obstacle D hi ho hp hF hF0 hFr hsep'

theorem residual_bound [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (s : ℝ) (ho : Ω ∈ 𝓝 p) (hp : p ∈ residual D Ω (fun _ => 1)) :
    BoundAt D s 0 (residual D Ω (fun _ => 1)) p := by
  intro c y hy he φ hφ hv h0 hsep
  subst p
  have ht := Jet.lower_limit hφ (c.metricInCoordinates_posDef D hy)
    (c.tensorInCoordinates D) s hv
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hpos
  have ht' : 0 < t := hpos
  apply smooth_chart_test hi hz s hy ho hp (Jet.lower_smooth φ y t)
    ((Jet.lower_grad hφ t).trans_ne hv) ((Jet.lower_self φ y t).trans h0)
  filter_upwards [hsep,Jet.lower_lt hφ ht'] with z hz' hl hs hn
  exact (hl hn).trans_le (hz' hs)

end Diffuse

end JSPPenrose.BrayHalf

