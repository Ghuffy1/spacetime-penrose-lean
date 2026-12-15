import JSPPenrose.AMOuterPlane
import JSPPenrose.TraceLevelTest

/-! The quadratic neck and its first two jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open FixedProfileJet Matrix
open scoped Matrix.Norms.Elementwise
variable {p z w : SpatialPoint} {d : SpatialPoint →L[ℝ] ℝ}
    {e : SpatialIndex} {s k ρ δ : ℝ} {g K : TensorField}

def saddle (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) : Field :=
  fun z => ‖z - p‖^2 - 8 * (d (z - p))^2

theorem saddle_smooth (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (saddle p d) := by
  unfold saddle
  exact (ContDiff.norm_sq (𝕜:=ℝ) (contDiff_id.sub contDiff_const)).sub
    (contDiff_const.mul ((d.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2))

theorem pd_affine (p z : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (i : I) :
    pd i (fun y => d (y - p)) z = d (spatialDirection i) := by
  simp only [pd,partialDerivative,map_sub,fderiv_sub_const,d.fderiv]

theorem affine_germ (p z : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) :
    Germ (fun y => d (y - p)) z :=
  Eventually.of_forall fun _ => d.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)

theorem pd_radius (p z : SpatialPoint) (i : I) :
    pd i (fun y => ‖y-p‖^2) z = 2 * (z i - p i) := by
  have ha (j : I) := (coord_germ j z).sub (germ_const z (p j))
  have hb (j : I) : pd i (fun y => (y j - p j)*(y j - p j)) z =
      2 * (z j - p j) * eye j i := by
    rw [pd_mul (ha j) (ha j),pd_sub (coord_germ _ _) (germ_const _ _),pd_coord,pd_const]
    ring
  simp only [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp only [sq]
  refine (partialDerivative_sum Finset.univ
    (fun j _ => ((ha j).mul (ha j)).diff) i).trans ?_
  change (∑ j, pd i (fun y => (y j - p j)*(y j - p j)) z) = _
  simp [hb,eye]

theorem pd_saddle (p z : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (i : I) :
    pd i (saddle p d) z = 2 * (z i - p i) - 16 * d (z-p) * d (spatialDirection i) := by
  have hg : Germ (fun y => ‖y-p‖^2) z :=
    Eventually.of_forall fun _ => ContDiffAt.norm_sq (𝕜:=ℝ) (contDiffAt_id.sub contDiffAt_const)
  have hd := affine_germ p z d
  unfold saddle
  rw [show (fun y => ‖y-p‖^2 - 8 * d (y-p)^2) =
      (fun y => ‖y-p‖^2 - 8 * (d (y-p)*d (y-p))) by simp only [sq],
    pd_sub hg ((germ_const _ _).mul (hd.mul hd)),
    pd_mul (germ_const _ _) (hd.mul hd),pd_mul hd hd,pd_radius,pd_const,pd_affine]
  ring

theorem pd_saddle_two (p z : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (i j : I) :
    pd i (pd j (saddle p d)) z =
      2 * eye j i - 16 * (d (spatialDirection i) * d (spatialDirection j)) := by
  have ha := (coord_germ j z).sub (germ_const z (p j))
  have hd := affine_germ p z d
  rw [show pd j (saddle p d) = _ from funext fun y => pd_saddle p y d j,
    pd_sub ((germ_const _ _).mul ha) (((germ_const _ _).mul hd).mul (germ_const _ _)),
    pd_mul (germ_const _ _) ha,pd_sub (coord_germ _ _) (germ_const _ _),
    pd_mul ((germ_const _ _).mul hd) (germ_const _ _),
    pd_mul (germ_const _ _) hd,pd_coord,pd_affine]
  simp only [pd_const]
  ring

def slope (d : SpatialPoint →L[ℝ] ℝ) : CartesianPoint := fun i => d (spatialDirection i)

theorem saddle_hessian (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (g : TensorField) :
    coordinateHessian g (saddle p d) p = (2:ℝ) • (1:CovariantTensor) -
      (16:ℝ) • vecMulVec (slope d) (slope d) := by
  ext i j
  change pd i (pd j (saddle p d)) p - ∑ a, _ * pd a (saddle p d) p = _
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.vecMulVec_apply]
  simp [pd_saddle_two,pd_saddle,eye,slope,eq_comm]

theorem dot_slope (d : SpatialPoint →L[ℝ] ℝ) (w : SpatialPoint) :
    (fun i => w i) ⬝ᵥ slope d = d w := by
  conv_rhs => rw [← spatial_sum w,map_sum]
  simp [dotProduct,slope]

end Sheets

end JSPPenrose.AMOuter.Curvature
