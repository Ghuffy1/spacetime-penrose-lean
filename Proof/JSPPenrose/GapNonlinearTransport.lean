import JSPPenrose.GapCorrectionSmooth
import JSPPenrose.GapImplicit

/-! A bounded family of exact local conformal transports with a specified normal row. -/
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

def correctionSource (G T Q : CovariantTensor) (a t : ℝ) :=
  T + t • ((2*a) • T + (a^2) • (G + t • T) - Q * G * Qᵀ)

def stepMatrix (Q : CovariantTensor) (t : ℝ) := 1 + t • Q

theorem correction_symmetric (hg : Gᵀ = G) (ht : Tᵀ = T) (Q : CovariantTensor) (a t : ℝ) :
    (correctionSource G T Q a t)ᵀ = correctionSource G T Q a t := by
  simp only [correctionSource,transpose_add,transpose_sub,transpose_smul,transpose_mul,
    transpose_transpose,ht,hg,mul_assoc]

theorem corrected_conformal
    (he : Q * G + G * Qᵀ = correctionSource G T Q a t + (2*a) • G) :
    stepMatrix Q t * G * (stepMatrix Q t)ᵀ = (1+t*a)^2 • (G + t • T) := by
  calc
    _ = G + t • (Q * G + G * Qᵀ) + (t^2) • (Q * G * Qᵀ) := by
      simp only [stepMatrix,transpose_add,transpose_one,transpose_smul,add_mul,mul_add,
        smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    _ = _ := by
      rw [he]
      ext i j
      simp only [correctionSource,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
      ring

abbrev TransportInput := CovariantTensor × CovariantTensor × CovariantTensor ×
  CartesianPoint × CartesianPoint
abbrev TransportUnknown := CovariantTensor × ℝ

def residual (z : (TransportInput × ℝ) × TransportUnknown) : TransportUnknown :=
  let G := z.1.1.1
  let H := z.1.1.2.1
  let T := z.1.1.2.2.1
  let T' := correctionSource G T z.2.1 z.2.2 z.1.2
  z.2 - linearCorrection G H T' z.1.1.2.2.2.1 z.1.1.2.2.2.2

theorem residual_zero (p : TransportInput) (y : TransportUnknown) :
    residual ((p,0),y) =
      y - linearCorrection p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp [residual,correctionSource]

theorem cd_source {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f g h : X → CovariantTensor} {r s : X → ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) (hr : ContDiffAt ℝ 1 r x)
    (hs : ContDiffAt ℝ 1 s x) :
    ContDiffAt ℝ 1 (fun z => correctionSource (f z) (g z) (h z) (r z) (s z)) x :=
  hg.add (hs.smul (((((contDiffAt_const (c:=(2:ℝ))).mul hr).smul hg).add
    ((hr.pow 2).smul (hf.add (hs.smul hg)))).sub
      (cd_product (cd_product hh hf) (cd_transpose hh))))

theorem residual_smooth (z : (TransportInput × ℝ) × TransportUnknown)
    (hn : covSquare z.1.1.1 z.1.1.2.2.2.1 ≠ 0) : ContDiffAt ℝ 1 residual z := by
  have hd : ContDiffAt ℝ 1 id z := contDiffAt_id
  have hp := hd.fst.fst
  have hg := hp.fst
  have ht := cd_source hg hp.snd.snd.fst hd.snd.fst hd.snd.snd hd.fst.snd
  exact hd.snd.sub (cd_correction hg hp.snd.fst ht hp.snd.snd.snd.fst hp.snd.snd.snd.snd hn)

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
