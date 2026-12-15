import JSPPenrose.AMOuterCommutator
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Maximum principle and tensor product rules for arbitrary elliptic contractions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {A : V₂} {p : SpatialPoint} {f g : Field}

theorem op_nonpos (hf : Germ f p) (hm : IsLocalMax f p) (hp : ∀ v, 0 ≤ bil A v v) :
    op A f p ≤ 0 := by
  have hb (v : V₁) : bil (hess f p) v v ≤ 0 := by
    have hh := hm.fderiv_fderiv_nonpos (hf.smooth.of_le (by simp))
      (∑ i, v i • spatialDirection i)
    simp only [map_sum,map_smul,_root_.sum_apply,
      _root_.smul_apply,smul_eq_mul,Finset.mul_sum] at hh
    rw [bil_sum]
    refine le_trans (le_of_eq ?_) hh
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hess_entry hf]; ring
  have hs : (mat (-hess f p)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · ext i j; simp [mat,hess_sym hf i j]
    · intro v
      rw [star_trivial,← mat_bil,← zero_sub, bil_sub,show bil 0 v v = 0 by simp [bil,mv,d₁]]
      exact sub_nonneg.mpr (hb v)
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hs
  have hv' : -hess f p = ∑ i, ot (v i) (v i) := by
    ext i j
    change mat (-hess f p) i j = _
    rw [hv]
    simp [Matrix.sum_apply,Matrix.vecMulVec,ot]
  have hq : 0 ≤ d₂ A (-hess f p) := by
    rw [hv',d₂_sum]
    exact Finset.sum_nonneg fun i _ => by rw [d₂_ot]; exact hp (v i)
  rw [← zero_sub,d₂_sub_right,show d₂ A 0 = 0 by simp [d₂,d₁]] at hq
  exact sub_nonneg.mp hq

theorem op_mul (A : V₂) (hf : Germ f p) (hg : Germ g p) :
    op A (fun z => f z * g z) p = g p * op A f p + f p * op A g p +
      bil A (grad f p) (grad g p) + bil A (grad g p) (grad f p) := by
  simp only [op,hess_mul hf hg,d₂_add_right,d₂_smul_right,d₂_ot,bil]

theorem op_const_mul (A : V₂) (a : ℝ) (hf : Germ f p) :
    op A (fun z => a * f z) p = a * op A f p := by
  have hc : hess (fun _ => a) p = 0 := by
    ext i j; exact (show pd j (pd i (fun _ => a)) p = 0 by
      rw [show pd i (fun _ => a) = fun _ => 0 from funext (pd_const a i),pd_const])
  rw [op_mul A (germ_const _ a) hf]
  simp [op,hc,d₂,bil,d₁,mv,grad,pd_const]

theorem op_add (A : V₂) (hf : Germ f p) (hg : Germ g p) :
    op A (fun z => f z + g z) p = op A f p + op A g p := by
  rw [op,hess_add hf hg,d₂_add_right]; rfl

theorem op_sum (A : V₂) {ι : Type*} [Fintype ι] {v : ι → Field}
    (h : ∀ i, Germ (v i) p) :
    op A (fun y => ∑ i, v i y) p = ∑ i, op A (v i) p := by
  rw [op,hess_sum h,d₂_sum]; rfl

end Higher

end JSPPenrose.AMOuter.Curvature
