import JSPPenrose.FlowChartCurve
import JSPPenrose.DilationCone

/-! One intrinsic short-time dilation on a whole neighborhood of any point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

lemma chart_box (hy : y ∈ c.chart.target) :
    ∃ (Φ : SpatialPoint × ℝ → SpatialPoint) (δ : ℝ), Box (c.vectorInCoordinates D.V) Φ y δ ∧
      ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target := by
  obtain ⟨Φ,hΦ,hv⟩ := germ_flow (f := c.vectorInCoordinates D.V) (x := y)
    ((c.chart.open_target.eventually_mem hy).mono fun _ h => coord_smooth c D.reg h)
  have ht := hv.self_of_nhds.1.continuousAt.tendsto
  rw [hΦ] at ht
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp (hv.and
    (ht.eventually (c.chart.open_target.eventually_mem hy)))
  refine ⟨Φ,d,⟨hd,fun _ hz => (hu hz).1.1,fun z hz => ?_,
    fun _ hz => (coord_smooth c D.reg (hu hz).2).differentiableAt (by simp),
    fun _ hz => (hu hz).1.2.2⟩, fun _ hz => (hu hz).2⟩
  exact (hu (pair_mem hz (show (0:ℝ) ∈ Ioo (-d) d from
    ⟨neg_neg_of_pos hd,hd⟩))).1.2.1

def shoot (c : SmoothCoordinateChart M) (Φ : SpatialPoint × ℝ → SpatialPoint) (t : ℝ) :=
  step c (fun x => Φ (x,t))

variable {Φ : SpatialPoint × ℝ → SpatialPoint}

lemma shoot_walk (B : Box (c.vectorInCoordinates D.V) Φ y δ)
    (hf : ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target)
    (hp : p ∈ c.chart.source) (hx : c.chart p ∈ ball y δ) :
    Walk D.V p δ (fun t => shoot c Φ t p) := by
  refine ⟨?_,fun s hs => ?_⟩
  · change c.chart.symm (Φ (c.chart p,0)) = _
    rw [B.initial _ hx,c.chart.left_inv hp]
  · have he := pair_mem hx hs
    exact (coordinate_curve c (f := fun t => Φ (c.chart p,t))
      (hf _ he) (B.deriv _ he)).hasMFDerivWithinAt

lemma shoot_scales (B : Box (c.vectorInCoordinates D.V) Φ y δ)
    (hf : ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target)
    (hp : p ∈ c.chart.source) (hx : c.chart p ∈ ball y δ)
    (ht : t ∈ Ioo (-δ) δ) : D.Scales (shoot c Φ t) t p := by
  have hs := B.smooth _ (pair_mem hx ht)
  have hd : ContDiffAt ℝ ∞ (fun z => Φ (z,t)) (c.chart p) :=
    hs.comp (c.chart p) (contDiffAt_id.prodMk contDiffAt_const)
  have hy := hf _ (pair_mem hx ht)
  refine ⟨step_smooth c (F := fun z => Φ (z,t)) hp hy hd,?_,fun v w => ?_⟩
  · have hr := B.scale_radius (D.R ∘ c.chart.symm)
      (fun z hz => (c.scalar_contDiffAt D.R D.smooth (hf _ hz)).differentiableAt (by simp))
      (fun z hz => (c.scalar_derivative_vectorInCoordinates _ D.smooth _ (hf _ hz)).trans
        (D.rate _)) hx ht
    rw [Function.comp_apply,Function.comp_apply,c.chart.left_inv hp] at hr
    exact hr
  · have hg := B.scale_metric (form c D.g)
      (fun _ hz => (form_smooth c D.g (hf _ hz)).differentiableAt (by simp))
      (fun _ hz => homothetic c D.g D.reg D.dilate (hf _ hz)) hx ht (push c p v) (push c p w)
    unfold shoot
    rw [step_metric c D.g hp hy hd,space_deriv (hs.differentiableAt (by simp)),
      space_deriv (hs.differentiableAt (by simp)),hg,push_metric c D.g hp]

theorem short (p : M) :
    ∃ (δ : ℝ) (_ : 0 < δ) (F : ℝ → M → M), ∀ᶠ x in 𝓝 p,
      Walk D.V x δ (fun t => F t x) ∧
      ∀ t : ℝ, |t| < δ → D.Scales (F t) t x := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.inside p)
  obtain ⟨Φ,δ,B,hf⟩ := chart_box c D (c.chart.map_source hp)
  refine ⟨δ,B.pos,shoot c Φ,?_⟩
  filter_upwards [c.chart.open_source.mem_nhds hp,
    c.chart.continuousAt hp (ball_mem_nhds _ B.pos)] with x hx hy
  exact ⟨shoot_walk c D B hf hx hy, fun t ht => shoot_scales c D B hf hx hy (abs_lt.mp ht)⟩

end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
