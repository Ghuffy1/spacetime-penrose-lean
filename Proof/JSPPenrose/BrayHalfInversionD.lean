import JSPPenrose.BrayHalfInversion
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfInversionDMeas : MeasurableSpace M := borel M
local instance BrayHalfInversionDBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Inversion


theorem regular (hT : 0 < T) (h : |val T x| = 1) : fderiv ℝ (val T) x ≠ 0 := by
  intro hd
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hv := ((smooth hT).differentiable (by simp) x).hasFDerivAt
  have hg : (fun z : SpatialPoint => ‖z‖^2 + T^2) * val T =
      fun z : SpatialPoint => 2 * ‖z‖^2 := by
    ext z
    change (‖z‖^2 + T^2) * val T z = _
    unfold val
    field_simp
  have hl := ((hn.add_const (T^2)).mul hv).fderiv
  rw [hg,hd,(hn.const_mul (2:ℝ)).fderiv] at hl
  have he := DFunLike.congr_fun hl x
  have hx := level hT h
  rw [abs_of_nonneg (nn T x)] at h
  simp only [smul_apply,add_apply,
    zero_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,h,
    smul_eq_mul,two_smul,hx] at he
  nlinarith

theorem equation (T : ℝ) (hx : x ≠ 0) (v : SpatialPoint) :
    ‖x‖^2 • (fderiv ℝ (refl T) x v) + (2 * ⟪x,v⟫) • refl T x = T^2 • v := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd := ((local_smooth hx T).differentiableAt (by simp)).hasFDerivAt
  have hg : (fun z : SpatialPoint => ‖z‖^2) • refl T =ᶠ[𝓝 x] T^2 • (id : SpatialPoint → SpatialPoint) := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hx] with y hy
    have hm := norm_pos_iff.mpr (show y ≠ 0 from hy)
    change ‖y‖^2 • ((T^2/‖y‖^2) • y) = T^2 • y
    rw [smul_smul,mul_div_cancel₀ _ (by positivity : ‖y‖^2 ≠ 0)]
  have he := DFunLike.congr_fun ((hn.smul hd).fderiv.symm.trans
    (hg.fderiv_eq.trans ((hasFDerivAt_id x).const_smul (T^2)).fderiv)) v
  simpa only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,two_smul,two_mul] using he

theorem derivative (T : ℝ) (hx : x ≠ 0) (v : SpatialPoint) :
    fderiv ℝ (refl T) x v = (T^2 / ‖x‖^2) • (v - (2*⟪x,v⟫ / ‖x‖^2) • x) := by
  have hn := norm_pos_iff.mpr hx
  apply (smul_right_injective (R:=ℝ) SpatialPoint (by positivity : ‖x‖^2 ≠ 0))
  dsimp only
  rw [eq_sub_iff_add_eq.mpr (equation T hx v),smul_smul,mul_div_cancel₀ _ (by positivity :
    ‖x‖^2 ≠ 0),smul_sub,smul_smul,refl,smul_smul]
  congr 2
  ring

end Inversion

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
