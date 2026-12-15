import JSPPenrose.AMOuterImplicit
import JSPPenrose.AMOuterAdapted
import JSPPenrose.AMOuterOnGraph

/-! Lifting the rotation to a smooth graph at an arbitrary Euclidean slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

abbrev Tube := SpatialPoint × ℝ

def affineMap (x : SpatialPoint) (r : ℝ) (L : Plane) (q : Tube) : SpatialPoint :=
  vec fun k => x k + r * (line (fun i => L.U i k) q.1 + L.n k * q.2)

def residual (f : Field) (x : SpatialPoint) (r : ℝ) (L : Plane) (q : Tube) : ℝ :=
  f (affineMap x r L q) - f x + r * (line L.v q.1 + L.a * q.2)

theorem affine_zero (x : SpatialPoint) (r : ℝ) (L : Plane) :
    affineMap x r L (0,0) = x := by ext k; simp [affineMap,vec,line]

theorem affine_axis (x : SpatialPoint) (r : ℝ) (L : Plane) (s : ℝ) :
    affineMap x r L (0,s) = x + s • r • vec L.n := by
  ext k
  simp [affineMap,vec,line]
  ring

theorem affine_smooth (x : SpatialPoint) (r : ℝ) (L : Plane) (q : Tube) :
    ContDiffAt ℝ ∞ (affineMap x r L) q := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  exact contDiffAt_const.add (contDiffAt_const.mul
    (((line_germ _ _).smooth.comp q contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)))

variable {f : Field} {x : SpatialPoint} {r : ℝ}

theorem residual_smooth (hf : Germ f x) (r : ℝ) (L : Plane) :
    ∀ᶠ z in 𝓝 ((0:SpatialPoint),(0:ℝ)), ContDiffAt ℝ ∞ (residual f x r L) z := by
  have hs : Germ f (affineMap x r L (0,0)) := by rw [affine_zero]; exact hf
  filter_upwards [(affine_smooth x r L (0,0)).continuousAt.eventually hs] with z hz
  exact ((hz.comp z (affine_smooth _ _ _ _)).sub contDiffAt_const).add
    (contDiffAt_const.mul (((line_germ _ _).smooth.comp z contDiffAt_fst).add
      (contDiffAt_const.mul contDiffAt_snd)))

theorem residual_der (hf : Germ f x) (r : ℝ) (L : Plane) :
    HasDerivAt (fun t => residual f x r L (0,t)) (r * (d₁ L.n (grad f x) + L.a)) 0 := by
  have ha : HasDerivAt (fun t => affineMap x r L (0,t)) (r • vec L.n) 0 := by
    simp_rw [affine_axis]
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (r • vec L.n)).const_add x)
  have hs : Germ f (affineMap x r L (0,0)) := by rw [affine_zero]; exact hf
  have he := hs.diff.hasFDerivAt.comp_hasDerivAt 0 ha
  have ht := (he.sub_const (f x)).add
    ((((hasDerivAt_id' (0:ℝ)).const_mul L.a).const_add (line L.v 0)).const_mul r)
  rw [affine_zero,map_smul,smul_eq_mul,fderiv_apply] at ht
  have h0 : ∑ i, pd i f x * vec L.n i = d₁ L.n (grad f x) := by rw [d₁_comm]; rfl
  rw [h0,mul_one,← mul_add] at ht
  exact ht

theorem graphPlane_norm (p : V₁) :
    (graphPlane p).a * (d₁ (graphPlane p).n p + (graphPlane p).a) = 1 := by
  change cosine p * (d₁ (cosine p • p) p + cosine p) = _
  rw [d₁_smul_left]
  linarith only [cosine_identity p]

theorem graphPlane_horizontal (p : V₁) (i : I) :
    d₁ ((graphPlane p).U i) p + (graphPlane p).v i = 0 := by
  have he := (graphPlane p).perp i
  change d₁ ((graphPlane p).U i) (cosine p • p) + (graphPlane p).v i * cosine p = 0 at he
  rw [d₁_smul_right] at he
  apply (mul_eq_zero.mp (show cosine p * (d₁ ((graphPlane p).U i) p + (graphPlane p).v i) = 0
    from ?_)).resolve_left (cosine_pos p).ne'
  linarith

theorem local_lift (hf : Germ f x) (hr : r ≠ 0) :
    ∃ g : Field, g 0 = 0 ∧ Germ g 0 ∧ ∀ᶠ z in 𝓝 0,
      residual f x r (graphPlane (grad f x)) (z,g z) = 0 := by
  let L := graphPlane (grad f x)
  have hz : residual f x r L (0,0) = 0 := by simp [residual,line,affine_zero]
  exact implicit_scalar (residual_smooth hf r L) hz (residual_der hf r L)
    (mul_ne_zero hr (right_ne_zero_of_mul_eq_one (graphPlane_norm _)))

end JSPPenrose.AMOuter.Curvature
