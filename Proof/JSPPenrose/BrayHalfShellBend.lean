import JSPPenrose.BrayHalfShellRates
import JSPPenrose.CompactModificationCharges

/-! Euclidean metric interpolation on the end and its two endpoint fluxes. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


def blend : ContDiffBump (0:SpatialPoint) := ⟨5/8,7/8,by norm_num,by norm_num⟩

def truncate : ContDiffBump (0:SpatialPoint) := ⟨33/8,35/8,by norm_num,by norm_num⟩

theorem zoom_one (χ : ContDiffBump (0:SpatialPoint)) (hR : 0 < R) (hx : ‖x‖ ≤ R*χ.rIn) :
    zoom χ R x = 1 := by
  apply χ.one_of_mem_closedBall
  rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    inv_mul_le_iff₀ hR]

theorem zoom_zero (χ : ContDiffBump (0:SpatialPoint)) (hR : 0 < R) (hx : R*χ.rOut ≤ ‖x‖) :
    zoom χ R x = 0 := by
  apply χ.zero_of_le_dist
  rwa [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    le_inv_mul_iff₀ hR]

def bend (G : TensorField) (R : ℝ) : TensorField :=
  fun x => zoom blend R x • (G x-1) + 1

theorem bend_inner (G : TensorField) (hR : 0 < R) (hx : ‖x‖ ≤ R*(5/8)) :
    bend G R x = G x := by
  rw [bend,zoom_one blend hR hx,one_smul,sub_add_cancel]

theorem bend_outer (G : TensorField) (hR : 0 < R) (hx : R*(7/8) ≤ ‖x‖) :
    bend G R x = 1 := by
  rw [bend,zoom_zero blend hR hx,zero_smul,zero_add]

theorem inner_germ (G : TensorField) (hR : 0 < R) (hx : ‖x‖ ≤ R/2) :
    bend G R =ᶠ[𝓝 x] G := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by linarith : ‖x‖ < R*(5/8)))] with y hy
  exact bend_inner G hR hy.le

theorem outer_germ (G : TensorField) (hR : 0 < R) (hx : R ≤ ‖x‖) :
    bend G R =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (by linarith : R*(7/8) < ‖x‖))] with y hy
  exact bend_outer G hR hy.le

theorem adm_germ (hr : 0 < r) (he : ∀ x : SpatialPoint, ‖x‖ = r → G =ᶠ[𝓝 x] F) :
    admEnergyFlux G r = admEnergyFlux F r := by
  unfold admEnergyFlux coordinateSphereIntegral
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun v =>
    energyFluxIntegrand_eq_of_germ (he _ (norm_coordinateSpherePoint hr.le v))

theorem bend_charges (G : TensorField) (hR : 0 < R) :
    admEnergyFlux (bend G R) (R/2) = admEnergyFlux G (R/2) ∧
      admEnergyFlux (bend G R) R = 0 := by
  refine ⟨adm_germ (by positivity) (fun _ hx => inner_germ G hR hx.le),?_⟩
  rw [adm_germ hR (fun _ hx => outer_germ G hR hx.ge), admEnergyFlux_const]

theorem smooth_bend (h : ContDiffAt ℝ ∞ G x) (R : ℝ) :
    ContDiffAt ℝ ∞ (bend G R) x :=
  ((smooth_zoom blend.contDiff R).contDiffAt.smul (h.sub contDiffAt_const)).add contDiffAt_const

theorem bend_symm (hs : ∀ x i j, G x i j = G x j i) (R : ℝ) (x : SpatialPoint)
    (i j : SpatialIndex) : bend G R x i j = bend G R x j i := by
  have ho : (1:CovariantTensor) i j = (1:CovariantTensor) j i := by
    simp only [Matrix.one_apply,eq_comm]
  simp only [bend,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,hs x i j,ho]

end JSPPenrose.BrayHalf.Shell
