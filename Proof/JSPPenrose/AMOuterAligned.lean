import JSPPenrose.AMOuterLift
import JSPPenrose.AMOuterEnergy

/-! Tangent coordinates exist independently at every scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def numerator (L : Plane) (g : Field) : Field := fun p => num L (grad g p)
def logNum (L : Plane) (g : Field) : Field :=
  fun p => Real.log (numerator L g p) - Real.log (numerator L g 0)

structure Aligned (f : Field) (x : SpatialPoint) (r : ℝ) (L : Plane) (g : Field) : Prop where
  base : Germ f x
  radius : 0 < r
  plane : L = graphPlane (grad f x)
  reg : Germ g 0
  height : g 0 = 0
  flat : ∀ i, pd i g 0 = 0
  chart : ∀ᶠ z in 𝓝 0, residual f x r L (z,g z) = 0

theorem centre_value {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {L : ℕ → Plane} {h : Seq}
    {n : ℕ} (hh : h n 0 = 0) : localMap x r L h n 0 = x n := by
  change affineMap (x n) (r n) (L n) (0,h n 0) = _
  rw [hh,affine_zero]

theorem onGraph_of_zero {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {L : ℕ → Plane} {h : Seq}
    {f : Field} {n : ℕ} (hf : Germ f (x n)) (hr : 0 < r n) (hg : Germ (h n) 0)
    (hh : h n 0 = 0) (he : ∀ᶠ z in 𝓝 0, residual f (x n) (r n) (L n) (z,h n z) = 0) :
    OnGraph f x r L h n 0 := by
  refine ⟨hr.ne',hg,by rw [centre_value hh]; exact hf,?_⟩
  filter_upwards [he] with z hz
  change f (localMap x r L h n z) - f (x n) + r n * time L h n z = 0 at hz
  linarith

theorem aligned_exists {x : SpatialPoint} {f : Field} (hf : Germ f x) {r : ℝ} (hr : 0 < r) :
    ∃ g : Field, Aligned f x r (graphPlane (grad f x)) g := by
  obtain ⟨g,hg,hs,he⟩ := local_lift hf hr.ne'
  refine ⟨g,hf,hr,rfl,hs,hg,fun i => ?_,he⟩
  have H := onGraph_of_zero (f:=f) (x:=fun _ => x) (r:=fun _ => r)
    (L:=fun _ => graphPlane (grad f x)) (h:=fun _ => g) (n:=0) hf hr hs hg he
  have hx := H.slope i
  rw [centre_value (h:=fun _ => g) (n:=0) hg,graphPlane_horizontal,zero_add] at hx
  exact (mul_eq_zero.mp hx).resolve_right (right_ne_zero_of_mul_eq_one (graphPlane_norm _))

variable {f g : Field} {x : SpatialPoint} {r : ℝ} {L : Plane}

theorem Aligned.num (H : Aligned f x r L g) : numerator L g 0 = cosine (grad f x) := by
  simp only [numerator,Curvature.num,d₁,grad,H.flat,mul_zero,Finset.sum_const_zero,sub_zero]
  rw [H.plane]
  rfl

theorem Aligned.num_pos (H : Aligned f x r L g) : 0 < numerator L g 0 := by
  rw [H.num]
  exact cosine_pos _

theorem Aligned.log_germ (H : Aligned f x r L g) : Germ (logNum L g) 0 :=
  logCtr_germ (d:=fun _ => numerator L g) (n:=0)
    (angle_germ (n:=0) (h:=fun _ => g) (v:=fun _ => L.v) (a:=fun _ => L.a) H.reg) H.num_pos.ne'

theorem Aligned.onGraph {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {L : ℕ → Plane} {h : Seq} {n : ℕ}
    (H : Aligned f (x n) (r n) (L n) (h n)) : OnGraph f x r L h n 0 :=
  onGraph_of_zero H.base H.radius H.reg H.height H.chart

end JSPPenrose.AMOuter.Curvature
