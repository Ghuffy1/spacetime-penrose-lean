import JSPPenrose.AMOuterNullZero
import JSPPenrose.AMOuterNullDecay

/-! A null limiting Killing pair on a boundaryless slice has identically zero norm and vanishing twist. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

lemma Null.locally_constant {f : X → ℝ} (hf : C∞ f) (he : (𝓡∂ 3).boundary X = ∅)
    (hz : ∀ x, ∂₃ f x = 0) : IsLocallyConstant f := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let c := interiorSmoothCoordinateChart x
  have hi : x ∈ (𝓡∂ 3).interior X := by
    by_contra h
    have hb : x ∈ (𝓡∂ 3).boundary X := ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
    simp [he] at hb
  have hs : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have hd : DifferentiableOn ℝ (f ∘ c.chart.symm) c.chart.target :=
    fun y hy => ((c.scalar_contDiffAt f hf hy).differentiableAt (by simp)).differentiableWithinAt
  have h0 : EqOn (fderiv ℝ (f ∘ c.chart.symm)) 0 c.chart.target := by
    intro y hy
    ext t
    rw [partial_scalar c hy ((hf _).mdifferentiableAt (by simp)),hz]
    rfl
  have ho := c.chart.open_target.isOpen_inter_preimage_of_fderiv_eq_zero hd h0 s
  have hm : c.chart x ∈ c.chart.target ∩ (f ∘ c.chart.symm) ⁻¹' s := by
    refine ⟨c.chart.map_source hs,?_⟩
    rwa [mem_preimage,Function.comp_apply,c.chart.left_inv hs]
  filter_upwards [c.chart.open_source.mem_nhds hs,
    (c.chart.continuousAt hs).preimage_mem_nhds (ho.mem_nhds hm)] with y hy hy'
  have h : f (c.chart.symm (c.chart y)) ∈ s := hy'.2
  rwa [c.chart.left_inv hy] at h

variable [T2Space X] [ConnectedSpace X]

theorem null_rigidity (A : End e d) (H : Equations R) (hu : ∀ x, 0 < R.u x)
    (hl : Falloff (R.u ∘ e.chart.symm) u)
    (hy : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) v)
    (hz : u^2 - ‖v‖^2 = 0) (he : (𝓡∂ 3).boundary X = ∅) :
    (∀ x, R.N x = 0) ∧ (∀ x, Vanishes R x) := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d A.decay
  have P : Null.Data e R u v := ⟨A,hl,hy,hz⟩
  have hzero := Null.zero H he A.decay A.core (P.decay_flux H) hu
  have hs (x) := Null.stationary H (hu x) (hzero x)
  refine ⟨?_,fun x => (hs x).1⟩
  have hc := Null.locally_constant R.regular he (fun x => (hs x).2)
  intro x
  apply tendsto_nhds_unique _ P.norm_limit
  apply (tendsto_const_nhds (x := R.N x)).congr'
  exact Eventually.of_forall fun y => hc.apply_eq_of_preconnectedSpace x y

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
