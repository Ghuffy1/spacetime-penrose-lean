import JSPPenrose.AMOuterCubic

/-! Euclidean metric and angle correction for the graph of the rescaled height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def stretch (h : Seq) : Seq :=
  fun n z => 1 + ∑ i, der h i n z * der h i n z

def damping (h : Seq) : Seq := fun n z => (stretch h n z)⁻¹

def correctionLog (h : Seq) : Seq := fun n z => (-1/2 : ℝ) * Real.log (stretch h n z)

def tangent (h : Seq) : Coefficients :=
  fun i j n z => eye i j - damping h n z * (der h i n z * der h j n z)

variable {R : Coefficients} {h : Seq} {A : V₂} {T : V₃}

theorem J₂.flat_prod {f g : Seq} {x y : V₁} {M N : V₂}
    (h : J₂ f 0 x M) (k : J₂ g 0 y N) :
    J₂ (fun n z => f n z * g n z) 0 0 (ot x y + ot y x) := by simpa using h.mul k

theorem Frame.stretch (F : Frame R h A T) :
    J₂ (Curvature.stretch h) 1 0 (sqMat A + sqMat A) := by
  have hq := J₂.sum fun i => (F.slope i).flat_prod (F.slope i)
  have hh := (J₂.fixed 1).add hq
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,sum_outer F.sym,add_zero,zero_add] at hh
  exact hh

theorem Frame.damping (F : Frame R h A T) :
    J₂ (Curvature.damping h) 1 0 (0 - (sqMat A + sqMat A)) := by
  refine (F.stretch.inv one_ne_zero).rewrite (by simp) (by simp) ?_
  ext; simp [ot]

theorem Frame.log (F : Frame R h A T) :
    J₂ (correctionLog h) 0 0 (0 - sqMat A) := by
  refine ((J₂.fixed (-1/2)).mul (F.stretch.log one_ne_zero)).rewrite (by simp) (by simp) ?_
  ext; simp [ot]; ring

theorem Frame.tangent (F : Frame R h A T) (i j : I) :
    J₂ (Curvature.tangent h i j) (eye i j) 0 (correction A i j) := by
  have ht := F.damping.mul ((F.slope i).flat_prod (F.slope j))
  refine ((J₂.fixed (eye i j)).sub ht).rewrite (by simp) (by simp) ?_
  ext; simp [ot,correction]

theorem tr_correction (A : V₂) (i j : I) :
    tr (correction A i j) = -2 * sqMat A i j := by
  simp only [tr_exp,correction,ot,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,zero_sub,Finset.sum_neg_distrib,Finset.sum_add_distrib,sqMat]
  change -(d₁ (A i) (A j) + d₁ (A j) (A i)) = _
  rw [d₁_comm (A j)]
  ring

theorem Frame.tangentLap (F : Frame R h A T) (i j : I) :
    JL (center R) (Curvature.tangent h i j) (eye i j) 0 (-2 * sqMat A i j) :=
  ((F.tangent i j).lap F.coeff).rewrite rfl rfl (tr_correction _ _ _)

theorem Frame.dampingLap (F : Frame R h A T) :
    JL (center R) (Curvature.damping h) 1 0 (-2 * d₂ A A) := by
  refine (F.damping.lap F.coeff).rewrite rfl rfl ?_
  simp only [tr_exp,Pi.neg_apply,Pi.add_apply,zero_sub,
    Finset.sum_neg_distrib,Finset.sum_add_distrib,sqMat,d₂]
  ring

end JSPPenrose.AMOuter.Curvature
