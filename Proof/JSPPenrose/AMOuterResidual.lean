import JSPPenrose.AMOuterContinuation

/-! Local graph inversion in an arbitrary orthogonal frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

def denom (L : Plane) (v : V₁) := d₁ L.n v + L.a

def good (L : Plane) (f : Field) (y : SpatialPoint) : Prop :=
  Germ f y ∧ 0 < denom L (grad f y) ∧ Wsq eye (grad f y) < 16 * denom L (grad f y)^2

def admissible (L : Plane) (f : Field) (x : SpatialPoint) : Relation :=
  fun p a => good L f (affineMap x 1 L (p,a)) ∧ residual f x 1 L (p,a) = 0

theorem denom_germ (L : Plane) (hf : Germ f y) :
    Germ (fun z => denom L (grad f z)) y :=
  (germ_d₁ (F:=fun _ => L.n) (G:=grad f) (fun _ => germ_const _ _) hf.pdiff).add
    (germ_const _ _)

theorem slope_germ (hf : Germ f y) : Germ (fun z => Wsq eye (grad f z)) y := by
  simp_rw [Wsq_eye]
  exact (germ_const _ _).add (germ_d₁ (F:=grad f) (G:=grad f) hf.pdiff hf.pdiff)

theorem good.near (h : good L f y) : ∀ᶠ z in 𝓝 y, good L f z := by
  have hd := (denom_germ L h.1).smooth.continuousAt
  have hw := (slope_germ h.1).smooth.continuousAt
  have hb : ContinuousAt (fun z => 16 * denom L (grad f z)^2) y :=
    continuousAt_const.mul (hd.pow 2)
  filter_upwards [h.1.near,hd.eventually (lt_mem_nhds h.2.1),
    hw.eventually_lt hb h.2.2] with z hz hv ht using ⟨hz,hv,ht⟩

theorem affine_shift (x p z : SpatialPoint) (L : Plane) (a b : ℝ) :
    affineMap x 1 L (p+z,a+b) = affineMap (affineMap x 1 L (p,a)) 1 L (z,b) := by
  ext k
  simp only [affineMap,vec,line,PiLp.add_apply, mul_add,Finset.sum_add_distrib]
  ring

theorem residual_shift (x p z : SpatialPoint) (L : Plane) (f : Field) (a b : ℝ) :
    residual f x 1 L (p+z,a+b) = residual f x 1 L (p,a) +
      residual f (affineMap x 1 L (p,a)) 1 L (z,b) := by
  simp only [residual,affine_shift,line,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem residual_axis (hf : Germ f (affineMap x 1 L (p,a))) :
    HasDerivAt (fun t => residual f x 1 L (p,t))
      (denom L (grad f (affineMap x 1 L (p,a)))) a := by
  have ha : HasDerivAt (fun t => affineMap x 1 L (p,t)) (vec L.n) a := by
    have he (t) : affineMap x 1 L (p,t) = affineMap x 1 L (p,0) + t • vec L.n := by
      ext k; simp [affineMap,vec]; ring
    rw [show (fun t => affineMap x 1 L (p,t)) = (fun t => affineMap x 1 L (p,0) + t • vec L.n) from funext he]
    simpa only [one_smul] using!
      (((hasDerivAt_id' a).smul_const (vec L.n)).const_add (affineMap x 1 L (p,0)))
  have he := hf.diff.hasFDerivAt.comp_hasDerivAt a ha
  have ht := (he.sub_const (f x)).add
    ((((hasDerivAt_id' a).const_mul L.a).const_add (line L.v p)).const_mul 1)
  rw [fderiv_apply] at ht
  have h0 : ∑ i, pd i f (affineMap x 1 L (p,a)) * vec L.n i =
      d₁ L.n (grad f (affineMap x 1 L (p,a))) := by rw [d₁_comm]; rfl
  rw [h0,mul_one,one_mul] at ht
  exact ht

end Inverse

end JSPPenrose.AMOuter.Curvature
