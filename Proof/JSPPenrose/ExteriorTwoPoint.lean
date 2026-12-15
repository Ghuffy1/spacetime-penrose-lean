import JSPPenrose.ExteriorRadialHessian
import JSPPenrose.EuclideanJointContact

/-! The joint second-derivative contact inequality for two different scalar functions at distinct endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open EuclideanJointContact
abbrev SecondForm := SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ

def secondForm (f : SpatialPoint → ℝ) (x : SpatialPoint) : SecondForm :=
  fderiv ℝ (fderiv ℝ f) x

theorem secondForm_congr {f g : SpatialPoint → ℝ} {x : SpatialPoint}
    (h : f =ᶠ[𝓝 x] g) : secondForm f x = secondForm g x := by
  have h' : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  exact h'.fderiv_eq

theorem two_function_contact {f g : SpatialPoint → ℝ} {x y : SpatialPoint}
    (hne : x ≠ y) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y)
    {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ ‖x-y‖)
    (hm : IsLocalMax (fun p : SpatialPoint × SpatialPoint => f p.1 - g p.2 - ψ ‖p.1-p.2‖) (x,y))
    (v w : SpatialPoint) :
    let e := direction (x-y)
    secondForm f x v v - secondForm g y w w ≤
      fderiv ℝ (fderiv ℝ ψ) ‖x-y‖ 1 1 * ⟪e, v-w⟫^2 +
        (deriv ψ ‖x-y‖ / ‖x-y‖) * (‖v-w‖^2 - ⟪e,v-w⟫^2) := by
  let u := fun z => if dist z x < dist z y then f z else g z
  have hx : u =ᶠ[𝓝 x] f := by
    have h : dist x x < dist x y := by simpa using dist_pos.mpr hne
    filter_upwards [(continuous_id.dist (continuous_const (y:=x))).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt h] with z hz
    exact ite_eq_left hz
  have hy : u =ᶠ[𝓝 y] g := by
    have h : dist y y < dist y x := by simpa using dist_pos.mpr hne.symm
    filter_upwards [(continuous_id.dist (continuous_const (y:=y))).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt h] with z hz
    exact ite_eq_right hz.not_gt
  have hm' : IsLocalMax (fun p : SpatialPoint × SpatialPoint => u p.1 - u p.2 - ψ ‖p.1-p.2‖) (x,y) := by
    apply hm.congr
    filter_upwards [continuous_fst.continuousAt.eventually hx,
      continuous_snd.continuousAt.eventually hy] with p hp hq
    rw [hp,hq]
  rw [← secondForm_congr hx,← secondForm_congr hy]
  exact joint_endpoint_hessian_bound u ψ x y hne (hf.congr_of_eventuallyEq hx)
    (hg.congr_of_eventuallyEq hy) hψ hm' v w

end JSPPenrose.FixedProfileJet.Exterior
