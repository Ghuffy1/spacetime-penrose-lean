import JSPPenrose.GapExpansionParts

/-! Continuous dependence of the order zero test terms on the chart point, covector and correction. -/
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

theorem symbol_limit (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef)
    (hx : Tendsto X μ (𝓝 x)) (hv : Tendsto V μ (𝓝 v)) :
    Tendsto (fun i => symbolTerm g (X i) (V i)) μ (𝓝 (symbolTerm g x v)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  unfold symbolTerm
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (((contDiffAt_coordinateChristoffel hg hp.det_pos.ne' k i j).continuousAt.tendsto).comp hx).mul
    (tendsto_pi_nhds.mp hv k)

theorem lower_limit (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef)
    (hk : ContinuousAt K x) (s : ℝ) (h : v ≠ 0)
    (hx : Tendsto X μ (𝓝 x)) (hv : Tendsto V μ (𝓝 v)) (ha : Tendsto E μ (𝓝 a)) :
    Tendsto (fun i => lowerTerm g K s (X i) (V i) (E i)) μ (𝓝 (lowerTerm g K s x v a)) := by
  have hG := (inv_smooth hg hp.det_pos.ne').continuousAt.tendsto.comp hx
  have hK := (tendsto_const_nhds (x := s) (f := μ)).smul (hk.tendsto.comp hx)
  have hH := ((ha.smul (tendsto_const_nhds (x := (1:CovariantTensor)))).add (symbol_limit hg hp hx hv)).neg
  exact tangential_limit hG hv hK hH tendsto_const_nhds tendsto_const_nhds
    (covSquare_pos hp.inv h)

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
