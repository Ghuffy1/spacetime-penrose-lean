import JSPPenrose.AMOuterSmall
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Composition and normalised translation in a fixed Cartesian coordinate ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def vec (x : V₁) : SpatialPoint := WithLp.toLp 2 x

def atPoint (X : I → Seq) (n : ℕ) (p : SpatialPoint) : SpatialPoint :=
  vec (fun i => X i n p)

theorem vec_apply (x : V₁) (i : I) : vec x i = x i := rfl

theorem spatial_sum (x : SpatialPoint) : ∑ i, x i • spatialDirection i = x := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,spatialDirection]
    using (EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr x

theorem fderiv_apply (f : Field) (p x : SpatialPoint) :
    fderiv ℝ f p x = ∑ i, pd i f p * x i := by
  conv_lhs => rw [← spatial_sum x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

variable {X : I → Seq} {n : ℕ} {p : SpatialPoint} {f : Field}

theorem atPoint_smooth (hx : ∀ i, Germ (X i n) p) :
    ContDiffAt ℝ ∞ (atPoint X n) p :=
  (contDiffAt_piLp 2).mpr fun i => (hx i).smooth

theorem atPoint_germ (hx : ∀ i, Germ (X i n) p) (hf : Germ f (atPoint X n p)) :
    Germ (fun z => f (atPoint X n z)) p := by
  have he := (atPoint_smooth hx).continuousAt.eventually hf
  filter_upwards [eventually_all.mpr hx,he] with z hz hez
  exact hez.comp z ((contDiffAt_piLp 2).mpr hz)

theorem pd_atPoint (hx : ∀ i, Germ (X i n) p) (hf : Germ f (atPoint X n p)) (i : I) :
    pd i (fun z => f (atPoint X n z)) p =
      ∑ j, pd j f (atPoint X n p) * pd i (X j n) p := by
  have hd := (atPoint_smooth hx).differentiableAt (by simp)
  change fderiv ℝ (f ∘ atPoint X n) p _ = _
  rw [fderiv_comp p hf.diff hd,ContinuousLinearMap.comp_apply,fderiv_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  have hz := (EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp p hd.hasFDerivAt
  exact (congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) hz.fderiv).symm

theorem trans_atPoint {v : ℕ → V₁} {d : Seq}
    (hx : ∀ i, Germ (X i n) p) (hf : Germ f (atPoint X n p)) :
    trans v d (fun n z => f (atPoint X n z)) n p =
      ∑ i, pd i f (atPoint X n p) * trans v d (X i) n p := by
  simp only [trans,der,pd_atPoint hx hf,zero_sub,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end JSPPenrose.AMOuter.Curvature
