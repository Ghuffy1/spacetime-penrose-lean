import JSPPenrose.GapLowerLimit
import JSPPenrose.GapExpansionTransform

/-! Limit of the lower bound when contact points merge and the comparison map approaches the identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


open Elliptic CoupledWarp
variable {ι : Type*} {μ : Filter ι} {X Y' N : ι → SpatialPoint} {V : ι → CartesianPoint}
    {W : ι → CovariantTensor} {E F : ι → ℝ}

theorem transfer_limit (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef)
    (hk : ContinuousAt K x) (s k : ℝ) (h : v ≠ 0)
    (hx : Tendsto X μ (𝓝 x)) (hy : Tendsto Y' μ (𝓝 x)) (hn : Tendsto N μ (𝓝 n))
    (hw : Tendsto W μ (𝓝 1)) (he : Tendsto E μ (𝓝 1)) (hf : Tendsto F μ (𝓝 0))
    (hv : Tendsto V μ (𝓝 v)) :
    Tendsto (fun i => transferValue g K s k (X i) (Y' i) (N i) (W i) (E i) (F i) (V i)) μ (𝓝 k) := by
  have hA : Continuous (fun p : CovariantTensor × CartesianPoint => p.1ᵀ *ᵥ p.2) := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct,transpose_apply]
    fun_prop
  have hB : Continuous (fun p : ℝ × SpatialPoint × CartesianPoint =>
      2*p.1*(p.2.1.ofLp ⬝ᵥ p.2.2)) := by
    unfold dotProduct
    fun_prop
  have hv' : Tendsto (fun i => (W i)ᵀ *ᵥ V i) μ (𝓝 v) := by
    simpa only [Function.comp_def,transpose_one,one_mulVec] using
      (hA.tendsto _).comp (hw.prodMk_nhds hv)
  have hb : Tendsto (fun i => 2*F i*((N i).ofLp ⬝ᵥ V i)) μ (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      (hB.tendsto _).comp (hf.prodMk_nhds (hn.prodMk_nhds hv))
  have h₁ := lower_limit hg hp hk s h hx hv' hb
  have h₂ := lower_limit hg hp hk s h hy hv (tendsto_const_nhds (x := (0:ℝ)))
  simpa only [one_mul,add_sub_cancel,transferValue] using
    h₁.add (he.mul ((tendsto_const_nhds (x := k)).sub h₂))

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
