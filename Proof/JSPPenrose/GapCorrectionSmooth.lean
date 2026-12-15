import JSPPenrose.GapLinearTransport

/-! Differentiability of the finite-dimensional right inverse used in conformal transport. -/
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f g h : X → CovariantTensor} {r v₁ v₂ : X → CartesianPoint}

theorem cd_dot (h₁ : ContDiffAt ℝ 1 v₁ x) (h₂ : ContDiffAt ℝ 1 v₂ x) :
    ContDiffAt ℝ 1 (fun z => v₁ z ⬝ᵥ v₂ z) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp h₁ i).mul (contDiffAt_pi.mp h₂ i)

theorem cd_act (hf : ContDiffAt ℝ 1 f x) (hr : ContDiffAt ℝ 1 r x) :
    ContDiffAt ℝ 1 (fun z => f z *ᵥ r z) x :=
  contDiffAt_pi.mpr fun i => cd_dot (contDiffAt_pi.mp hf i) hr

theorem cd_outer (h₁ : ContDiffAt ℝ 1 v₁ x) (h₂ : ContDiffAt ℝ 1 v₂ x) :
    ContDiffAt ℝ 1 (fun z => vecMulVec (v₁ z) (v₂ z)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (contDiffAt_pi.mp h₁ i).mul (contDiffAt_pi.mp h₂ j)

theorem cd_transpose (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun z => (f z)ᵀ) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (contDiffAt_pi.mp hf j) i

theorem cd_product (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 1 (fun z => f z * g z) x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hf i) k).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hg k) j)

theorem cd_correction (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hh : ContDiffAt ℝ 1 h x) (h₁ : ContDiffAt ℝ 1 v₁ x) (h₂ : ContDiffAt ℝ 1 v₂ x)
    (hn : covSquare (f x) (v₁ x) ≠ 0) :
    ContDiffAt ℝ 1 (fun z => linearCorrection (f z) (g z) (h z) (v₁ z) (v₂ z)) x := by
  have ha : ContDiffAt ℝ 1 (fun z => dilation (f z) (h z) (v₁ z) (v₂ z)) x :=
    ((cd_dot h₁ (cd_act hf h₂)).sub (contDiffAt_const.mul (cd_dot h₁ (cd_act hh h₁)))).div
      (cd_dot h₁ (cd_act hf h₁)) hn
  have hZ := ((contDiffAt_const (c:=(1/2:ℝ))).smul hh).add (ha.smul hf)
  have hv := (cd_act hf h₂).sub (cd_act hZ h₁)
  exact (cd_product (hZ.add ((cd_outer h₁ hv).sub (cd_outer hv h₁))) hg).prodMk ha

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
