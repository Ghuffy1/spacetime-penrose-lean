import JSPPenrose.AMOuterEuclidean

/-! The actual weighted test is independent of which graph parameterisation is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}

theorem tangent_equality (L : Plane) :
    (fun i j => tangent h i j n p) = tangentInv L (grad (h n) p) eye := by
  ext i j
  rw [ginv_eye]
  rfl

theorem OnGraph.axial_value (G : OnGraph f x r L h n p)
    (hd : 0 < num (L n) (grad (h n) p)) :
    axial h (angle h (vseq L) (aseq L)) (vseq L) n p = r n * origAxial f (localMap x r L h n p) := by
  let d := angle h (vseq L) (aseq L)
  have he : (fun i => vertical h d (vseq L) i n p) = vertTang (L n) (grad (h n) p) eye := by
    ext i
    rw [vert_eye]
    rfl
  change d₁ (fun i => vertical h d (vseq L) i n p) (grad (logAngle h d n) p) = _
  rw [he,G.log_deriv hd,G.slope.vert eye (Wsq_eye_pos _),d₁_smul_right,G.slope.dual.pair]
  rfl

theorem OnGraph.grad_value (G : OnGraph f x r L h n p)
    (hd : 0 < num (L n) (grad (h n) p)) :
    gradSq h (logAngle h (angle h (vseq L) (aseq L))) n p =
      r n ^ 2 * origGrad f (localMap x r L h n p) := by
  let y := grad (logAngle h (angle h (vseq L) (aseq L)) n) p
  change bil (fun i j => tangent h i j n p) y y = _
  unfold y
  rw [tangent_equality (L n),G.slope.tangent sym_eye (Wsq_eye_pos _),G.log_deriv hd,
    bil_smul_left,bil_smul_right,G.slope.dual.bilinear]
  unfold origGrad
  ring

theorem OnGraph.curv_value (G : OnGraph f x r L h n p)
    (hd : 0 < num (L n) (grad (h n) p)) :
    curvatureSq h n p = r n ^ 2 * origCurv f (localMap x r L h n p) := by
  change (Curvature.stretch h n p)⁻¹ * squareTrace (fun i j => tangent h i j n p) (hess (h n) p) = _
  rw [G.stretch,tangent_equality (L n),G.slope.tangent sym_eye (Wsq_eye_pos _),
    G.hessian,squareTrace_smul,G.slope.dual.square]
  unfold origCurv
  have hf := Wsq_eye_pos (grad f (localMap x r L h n p))
  field_simp

theorem OnGraph.test_value (G : OnGraph f x r L h n p)
    (hd : 0 < num (L n) (grad (h n) p)) (c : Seq) (e : ℕ → ℝ) :
    weightedTest h (angle h (vseq L) (aseq L)) (vseq L) e c n p =
      r n ^ 2 * (c n p * energy (e n) f (localMap x r L h n p)) := by
  simp only [weightedTest,test,tilted,G.log_value hd,G.grad_value hd,G.axial_value hd,G.curv_value hd]
  unfold energy
  ring

end JSPPenrose.AMOuter.Curvature
