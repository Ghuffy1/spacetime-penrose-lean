import JSPPenrose.AMOuterAligned

/-! Curvature and angle energy in an adapted frame at the centre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def localCurv (g : Field) : ℝ := d₂ (hess g 0) (hess g 0)
def localY (L : Plane) (g : Field) := grad (logNum L g) 0
def localGrad (L : Plane) (g : Field) : ℝ := d₁ (localY L g) (localY L g)
def localSize (L : Plane) (g : Field) := localCurv g + localGrad L g

theorem size_nonneg (L : Plane) (g : Field) : 0 ≤ localSize L g :=
  add_nonneg (d₂_nonneg _) (d₁_nonneg _)

variable {f g : Field} {x : SpatialPoint} {r : ℝ} {L : Plane}

theorem squareTrace_eye {H : V₂} (hs : Sym H) : squareTrace eye H = d₂ H H := by
  have he : compose eye H = H := by ext i j; simp [compose,eye]
  rw [squareTrace,he]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]

theorem Aligned.tangent {g : Seq} {n : ℕ} (H : Aligned f x r L (g n)) :
    (fun i j => Curvature.tangent g i j n 0) = eye := by
  ext i j
  simp [Curvature.tangent,der,H.flat]

theorem Aligned.damping {g : Seq} {n : ℕ} (H : Aligned f x r L (g n)) :
    Curvature.damping g n 0 = 1 := by simp [Curvature.damping,stretch,der,H.flat]

theorem Aligned.nabla {g : Seq} {n : ℕ} {D : Seq} (H : Aligned f x r L (g n))
    (he : D n = numerator L (g n)) : grad (logAngle g D n) 0 = localY L (g n) := by
  have hz : Germ (logCtr D n) 0 := by
    unfold logCtr; rw [he]; exact H.log_germ
  have ht : Germ (correctionLog g n) 0 :=
    (germ_const _ _).mul ((stretch_germ H.reg).log (stretch_pos _ _ _).ne')
  ext i
  change pd i (fun z => logCtr D n z + correctionLog g n z) 0 = _
  rw [pd_add hz ht]
  have hd : pd i (correctionLog g n) 0 = 0 := by
    have hs := correction_deriv (h:=g) (n:=n) H.reg i
    simp only [der,H.flat,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero] at hs
    exact hs
  rw [hd,add_zero]
  unfold logCtr; rw [he]; rfl

theorem Aligned.curvature (H : Aligned f x r L g) :
    r^2 * origCurv f x = localCurv g := by
  let h : Seq := fun _ => g
  have G := H.onGraph (x:=fun _ => x) (r:=fun _ => r) (L:=fun _ => L) (h:=h) (n:=0)
  have ht := G.curv_value H.num_pos
  rw [centre_value (h:=h) (n:=0) H.height] at ht
  rw [← ht]
  change Curvature.damping h 0 0 * squareTrace (fun i j => Curvature.tangent h i j 0 0)
    (hess (h 0) 0) = _
  rw [H.damping (g:=h) (n:=0),H.tangent (g:=h) (n:=0),one_mul,
    squareTrace_eye (hess_sym H.reg)]
  rfl

theorem Aligned.gradient (H : Aligned f x r L g) :
    r^2 * origGrad f x = localGrad L g := by
  let h : Seq := fun _ => g
  let d := angle h (fun _ => L.v) (fun _ => L.a)
  have G := H.onGraph (x:=fun _ => x) (r:=fun _ => r) (L:=fun _ => L) (h:=h) (n:=0)
  have ht := G.grad_value H.num_pos
  rw [centre_value (h:=h) (n:=0) H.height] at ht
  rw [← ht]
  change bil (fun i j => Curvature.tangent h i j 0 0) (grad (logAngle h d 0) 0)
    (grad (logAngle h d 0) 0) = _
  rw [H.tangent (g:=h) (n:=0),H.nabla (g:=h) (n:=0) (D:=d) rfl,bil_eye]
  rfl

theorem Aligned.axial (H : Aligned f x r L g) :
    r * origAxial f x = d₁ L.v (localY L g) := by
  let h : Seq := fun _ => g
  let d := angle h (fun _ => L.v) (fun _ => L.a)
  have G := H.onGraph (x:=fun _ => x) (r:=fun _ => r) (L:=fun _ => L) (h:=h) (n:=0)
  have ht := G.axial_value H.num_pos
  rw [centre_value (h:=h) (n:=0) H.height] at ht
  rw [← ht]
  have he : (fun i => vertical h d (fun _ => L.v) i 0 0) = L.v := by
    ext i; simp [vertical,h,der,H.flat]
  change d₁ (fun i => vertical h d (fun _ => L.v) i 0 0) (grad (logAngle h d 0) 0) = _
  rw [he,H.nabla (g:=h) (n:=0) (D:=d) rfl]

end JSPPenrose.AMOuter.Curvature
