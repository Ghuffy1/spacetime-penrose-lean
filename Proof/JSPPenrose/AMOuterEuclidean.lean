import JSPPenrose.AMOuterSecondGraph
import JSPPenrose.AMOuterExclusion

/-! Euclidean functions used to test graph curvature in a fixed spatial chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def heightLog (f : Field) : Field := fun z => -1/2 * Real.log (1 + d₁ (grad f z) (grad f z))

def origCurv (f : Field) : Field :=
  fun z => (Wsq eye (grad f z))⁻¹ * squareTrace (graphInv eye (grad f z)) (hess f z)

def origGrad (f : Field) : Field := fun z =>
  bil (graphInv eye (grad f z)) (grad (heightLog f) z) (grad (heightLog f) z)

def origAxial (f : Field) : Field := fun z =>
  d₁ (projVert eye (grad f z)) (grad (heightLog f) z)

def energy (e : ℝ) (f : Field) : Field := fun z =>
  weight e (heightLog f z) * (origGrad f z +
    tilt (blend e (heightLog f z)) * (origAxial f z * origAxial f z) + 3/7 * origCurv f z)

theorem Wsq_eye (x : V₁) : Wsq eye x = 1 + d₁ x x := by rw [Wsq,bil_eye]

theorem Wsq_eye_pos (x : V₁) : 0 < Wsq eye x := by
  rw [Wsq_eye]
  exact add_pos_of_pos_of_nonneg zero_lt_one (d₁_nonneg _)

theorem sym_eye : Sym eye := by intro i j; simp [eye,eq_comm]

theorem bil_zero (x y : V₁) : bil 0 x y = 0 := by simp [bil,mv,d₁]

theorem ambient_eye (L : Plane) (X : V₁) :
    ambientLength L X eye = 1 + d₁ X X := by
  simp [ambientLength,bil_zero]

theorem ginv_eye (L : Plane) (X : V₁) (i j : I) :
    tangentInv L X eye i j = eye i j - (1 + d₁ X X)⁻¹ * (X i * X j) := by
  simp [tangentInv,ambientMixed,ambient_eye,bil_zero]

theorem vert_eye (L : Plane) (X : V₁) (i : I) :
    vertTang L X eye i = L.v i + num L X * (1 + d₁ X X)⁻¹ * X i := by
  simp [vertTang,ambientMixed,ambient_eye,bil_zero,mul_assoc]

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}

theorem OnGraph.stretch (G : OnGraph f x r L h n p) :
    Curvature.stretch h n p = (num (L n) (grad (h n) p))^2 *
      Wsq eye (grad f (localMap x r L h n p)) := by
  rw [← G.slope.length,ambient_eye]
  rfl

theorem OnGraph.log_value (G : OnGraph f x r L h n p) (hd : 0 < num (L n) (grad (h n) p)) :
    actualLog h (angle h (vseq L) (aseq L)) n p = heightLog f (localMap x r L h n p) := by
  change Real.log (num (L n) (grad (h n) p)) + -1/2 * Real.log (Curvature.stretch h n p) = _
  rw [G.stretch,Real.log_mul (by positivity) (Wsq_eye_pos _).ne',Real.log_pow,Wsq_eye]
  unfold heightLog
  push_cast
  ring

theorem heightLog_germ (hf : Germ f p) : Germ (heightLog f) p := by
  have hg : Germ (fun z => d₁ (grad f z) (grad f z)) p :=
    germ_sum fun i => (hf.pdiff i).mul (hf.pdiff i)
  have he := (germ_const p 1).add hg
  have hp : 0 < 1 + d₁ (grad f p) (grad f p) :=
    add_pos_of_pos_of_nonneg zero_lt_one (d₁_nonneg _)
  exact (germ_const _ _).mul (he.log hp.ne')

theorem OnGraph.pos_near (G : OnGraph f x r L h n p) (hd : 0 < num (L n) (grad (h n) p)) :
    ∀ᶠ z in 𝓝 p, 0 < num (L n) (grad (h n) z) :=
  (angle_germ (v:=vseq L) (a:=aseq L) G.high).smooth.continuousAt.eventually (Ioi_mem_nhds hd)

theorem OnGraph.log_deriv (G : OnGraph f x r L h n p) (hd : 0 < num (L n) (grad (h n) p)) :
    grad (logAngle h (angle h (vseq L) (aseq L)) n) p =
      r n • mv (axes (L n) (grad (h n) p)) (grad (heightLog f) (localMap x r L h n p)) := by
  let d := angle h (vseq L) (aseq L)
  have he : logAngle h d n =ᶠ[𝓝 p] fun z =>
      heightLog f (localMap x r L h n z) - Real.log (d n 0) := by
    filter_upwards [G.near,G.pos_near hd] with z hz hk
    rw [← hz.log_value hk]
    unfold logAngle logCtr actualLog d
    ring
  have hg := heightLog_germ G.base
  have hf : Germ (fun z => heightLog f (localMap x r L h n z)) p :=
    atPoint_germ (germ_position G.high) hg
  ext i
  refine (pd_congr he i).self_of_nhds.trans ?_
  rw [pd_sub hf (germ_const _ _),pd_const,sub_zero,pd_pull G.high hg]
  rfl

end JSPPenrose.AMOuter.Curvature
