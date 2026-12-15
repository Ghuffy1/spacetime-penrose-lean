import JSPPenrose.AMOuterFlowChart

/-! Gluing the local integral curves, including joint smoothness in time and initial point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.Orthogonal
open Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {V : SpatialVectorField M} {y : SpatialPoint} {p : M} {δ t r : ℝ}
    {f : M → ℝ} {D : SmoothInitialData M}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "ι₃" => 𝓡∂ 3
local notation "ι₂" => 𝓡 2
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)
open Classical
def reaches (V : SpatialVectorField M) (t : ℝ) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (d : ℝ), |t| < d ∧ Walk V x d γ ∧ γ t = y

def advance (V : SpatialVectorField M) (z : ℝ × M) : M :=
  if h : ∃ y, reaches V z.1 z.2 y then h.choose else z.2

variable [T2Space M] (hi : ∀ x : M, (ι₃).IsInteriorPoint x) (hV : Regular V)
include hi hV

theorem advance_eq {γ : ℝ → M} (ht : |t| < δ) (h : Walk V p δ γ) :
    advance V (t,p) = γ t := by
  have hn : ∃ y, reaches V t p y := ⟨γ t,γ,δ,ht,h,rfl⟩
  unfold advance
  split
  next hc =>
    obtain ⟨η,d,h₁,h₂,he⟩ := hc.choose_spec
    exact he.symm.trans (walk_agree hi hV h₂ h h₁ ht)
  next hc => exact False.elim (hc hn)

theorem advance_zero (p : M) : advance V (0,p) = p := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hi p)
  obtain ⟨Φ,d,B,hf⟩ := chart_box c hV (c.chart.map_source hp)
  have hw := shoot_walk c B hf hp (mem_ball_self B.pos)
  exact (advance_eq hi hV (by simpa using B.pos : |(0:ℝ)| < d) hw).trans hw.1

theorem advance_near (p : M) :
    ∀ᶠ z : ℝ × M in 𝓝 (0,p), ContMDiffAt (𝓘(ℝ,ℝ).prod ι₃) ι₃ ∞ (advance V) z ∧
      HasMFDerivAt ι₁ ι₃ (fun t => advance V (t,z.2)) z.1
        ((1:ℝ →L[ℝ] ℝ).smulRight (V (advance V z))) := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hi p)
  obtain ⟨Φ,d,B,hf⟩ := chart_box c hV (c.chart.map_source hp)
  have ht : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < d :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using B.pos))
  have hh : ∀ᶠ z : ℝ × M in 𝓝 (0,p), z.2 ∈ c.chart.source ∧
      c.chart z.2 ∈ ball (c.chart p) d ∧ |z.1| < d := by
    have h : ∀ᶠ x in 𝓝 p, c.chart x ∈ ball (c.chart p) d :=
      c.chart.continuousAt hp (ball_mem_nhds _ B.pos)
    have hv : Tendsto Prod.snd (𝓝 ((0:ℝ),p)) (𝓝 p) := continuous_snd.continuousAt
    have ht' : Tendsto Prod.fst (𝓝 ((0:ℝ),p)) (𝓝 0) := continuous_fst.continuousAt
    exact (hv.eventually (c.chart.open_source.eventually_mem hp)).and
      ((hv.eventually h).and (ht'.eventually ht))
  have he : advance V =ᶠ[𝓝 (0,p)] (fun z => shoot c Φ z.1 z.2) :=
    hh.mono fun _ h => advance_eq hi hV h.2.2 (shoot_walk c B hf h.1 h.2.1)
  filter_upwards [hh,he.eventuallyEq_nhds] with z hz h
  refine ⟨(shoot_smooth c B hf hz.1 hz.2.1 hz.2.2).congr_of_eventuallyEq h,?_⟩
  have hγ : (fun t => advance V (t,z.2)) =ᶠ[𝓝 z.1] (fun t => shoot c Φ t z.2) :=
    (isOpen_Ioo.eventually_mem (abs_lt.mp hz.2.2)).mono fun _ h' =>
      advance_eq hi hV (abs_lt.mpr h') (shoot_walk c B hf hz.1 hz.2.1)
  have hv := ((shoot_walk c B hf hz.1 hz.2.1).2 _ (abs_lt.mp hz.2.2)).hasMFDerivAt
    (isOpen_Ioo.mem_nhds (abs_lt.mp hz.2.2))
  apply (hv.congr_of_eventuallyEq_abuse hγ).congr_mfderiv
  rw [h.eq_of_nhds]

end AMOuter.Orthogonal
end JSPPenrose.FixedProfileJet.ExhaustionData
