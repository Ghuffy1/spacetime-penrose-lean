import JSPPenrose.AMOuterMinPlane

/-! Continuous dependence of the tangential trace on a nonzero coordinate conormal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Matrix
variable {x : SpatialPoint} {q : ℕ → SpatialPoint}

abbrev Co := SpatialPoint →L[ℝ] ℝ

def components (d : Co) : CartesianPoint := fun i => d (spatialDirection i)

def pullTrace (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (d : Co) : ℝ :=
  FixedProfileJet.tensorTrace (tangentMatrix (c.metricInCoordinates D x)⁻¹ (components d) 0)
    (c.tensorInCoordinates D x)

variable {d : Co} {A : ℕ → Co}

theorem components_nonzero (hd : d ≠ 0) : components d ≠ 0 := by
  intro h
  apply hd
  ext v
  have he (i : SpatialIndex) : d (spatialDirection i) = 0 := congrFun h i
  rw [decompose_direction v,map_sum]
  simp [he]

theorem components_limit (h : Tendsto A atTop (𝓝 d)) :
    Tendsto (components ∘ A) atTop (𝓝 (components d)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact ((show Continuous (fun d : Co => d (spatialDirection i)) by fun_prop).tendsto d).comp h

theorem pullTrace_scale (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (ha : α ≠ 0) (d : Co) : pullTrace D c x (α • d) = pullTrace D c x d := by
  have he : components (α • d) = α • components d := rfl
  unfold pullTrace
  rw [he]
  apply congrArg (fun H => FixedProfileJet.tensorTrace H (c.tensorInCoordinates D x))
  unfold tangentMatrix
  rw [covSquare_scale,add_zero,add_zero,mul_inv]
  apply congrArg ((c.metricInCoordinates D x)⁻¹ - ·)
  ext i j
  simp only [Matrix.smul_apply,vecMulVec_apply,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [show ∀ u v w : ℝ, ((α^2)⁻¹ * u) * ((α*v)*(α*w)) = u*(v*w) from
    fun u v w => by field_simp]

theorem pullTrace_value (D : SmoothInitialData M) (hx : x ∈ c.chart.target) (hf : C∞ f) :
    pullTrace D c x (fderiv ℝ (f ∘ c.chart.symm) x) = D.levelTensorTrace f (c.chart.symm x) :=
  level_tangent_trace D D.secondFundamentalForm hx (hf.mdifferentiable (by simp) _)

attribute [local irreducible] covSquare

theorem trace_tendsto {G K : ℕ → CovariantTensor} {g k : CovariantTensor}
    {v : ℕ → CartesianPoint} {w : CartesianPoint} (hg : Tendsto G atTop (𝓝 g))
    (hk : Tendsto K atTop (𝓝 k)) (hv : Tendsto v atTop (𝓝 w)) (hp : 0 < covSquare g w) :
    Tendsto (fun n => FixedProfileJet.tensorTrace (tangentMatrix (G n) (v n) 0) (K n)) atTop
      (𝓝 (FixedProfileJet.tensorTrace (tangentMatrix g w 0) k)) := by
  have hz (J : CovariantTensor) : FixedProfileJet.tensorTrace J 0 = 0 := by
    simp [FixedProfileJet.tensorTrace]
  have ht := tangential_limit hg hv hk (tendsto_const_nhds (x:=(0:CovariantTensor)))
    tendsto_const_nhds tendsto_const_nhds hp
  simp only [tangentialValue,hz,mul_zero,add_zero] at ht
  exact ht

theorem pullTrace_limit (D : SmoothInitialData M) (hx : x ∈ c.chart.target) (hd : d ≠ 0)
    (hq : Tendsto q atTop (𝓝 x)) (ha : Tendsto A atTop (𝓝 d)) :
    Tendsto (fun n => pullTrace D c (q n) (A n)) atTop (𝓝 (pullTrace D c x d)) := by
  let G := fun y => (c.metricInCoordinates D y)⁻¹
  let K := c.tensorInCoordinates D
  have hp := c.metricInCoordinates_posDef D hx
  have hg : Tendsto (G ∘ q) atTop (𝓝 (G x)) :=
    (inv_smooth (c.metricInCoordinates_contDiffAt D hx) hp.det_pos.ne').continuousAt.tendsto.comp hq
  have hk : Tendsto (K ∘ q) atTop (𝓝 (K x)) :=
    (c.tensorInCoordinates_contDiffAt D hx).continuousAt.tendsto.comp hq
  exact trace_tendsto hg hk (components_limit ha) (covSquare_pos hp.inv (components_nonzero hd))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
