import JSPPenrose.BrayHalfPortalReflect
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

local instance BrayHalfInversionMeas : MeasurableSpace M := borel M
local instance BrayHalfInversionBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Inversion


def val (T : ℝ) (x : SpatialPoint) := 2 * ‖x‖^2 / (‖x‖^2 + T^2)

def refl (T : ℝ) (x : SpatialPoint) := (T^2 / ‖x‖^2) • x

theorem smooth (hT : 0 < T) : ContDiff ℝ ∞ (val T) := by
  have hn : ContDiff ℝ ∞ (fun x : SpatialPoint => ‖x‖^2) := contDiff_norm_sq ℝ
  unfold val
  exact ((contDiff_const (c:=(2:ℝ))).mul hn).div (hn.add (contDiff_const (c:=T^2)))
    (fun x => by change ‖x‖^2 + T^2 ≠ 0; positivity)

theorem nn (T : ℝ) (x : SpatialPoint) : 0 ≤ val T x := by unfold val; positivity

theorem lt (hT : 0 < T) : |val T x| < 1 ↔ ‖x‖ < T := by
  rw [abs_of_nonneg (nn T x),val,div_lt_iff₀ (by positivity : 0 < ‖x‖^2 + T^2)]
  constructor
  · intro h
    by_contra! hn
    nlinarith
  intro h
  nlinarith [norm_nonneg x]

theorem level (hT : 0 < T) (h : |val T x| = 1) : ‖x‖ = T := by
  rw [abs_of_nonneg (nn T x),val,div_eq_iff (by positivity : ‖x‖^2 + T^2 ≠ 0)] at h
  nlinarith [norm_nonneg x]

theorem width (hT : 0 < T) (h : 1/2 ≤ |val T x|) : T/3 < ‖x‖ := by
  rw [abs_of_nonneg (nn T x),val,le_div_iff₀ (by positivity : 0 < ‖x‖^2 + T^2)] at h
  by_contra! hn
  nlinarith [norm_nonneg x]

theorem away (hT : 0 < T) (h : wallBand (val T x)) : x ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by positivity : 0 < T/3) (width hT h.1.le))

theorem norm (T : ℝ) (x : SpatialPoint) : ‖refl T x‖ = T^2 / ‖x‖ := by
  rw [refl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ T^2 / ‖x‖^2)]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  field_simp

theorem mirror (hT : 0 < T) (h : wallBand (val T x)) :
    val T (refl T x) = turn (val T x) := by
  rw [turn,ite_eq_left (lt_of_le_of_ne (nn T x) h.not_zero.symm),val,val,norm]
  have hx := norm_pos_iff.mpr (away hT h)
  field_simp
  ring

theorem fixed (hT : 0 < T) (h : |val T x| = 1) : refl T x = x := by
  rw [refl,level hT h,div_self (by positivity : T^2 ≠ 0),one_smul]

theorem involutive (hT : 0 < T) (h : wallBand (val T x)) : refl T (refl T x) = x := by
  have hx := norm_pos_iff.mpr (away hT h)
  rw [refl,norm,refl,smul_smul]
  rw [show T^2 / (T^2 / ‖x‖)^2 * (T^2 / ‖x‖^2) = 1 by field_simp,one_smul]

theorem local_smooth (hx : x ≠ 0) (T : ℝ) : ContDiffAt ℝ ∞ (refl T) x := by
  have hp := norm_pos_iff.mpr hx
  have hn : ContDiffAt ℝ ∞ (fun x : SpatialPoint => ‖x‖^2) x := (contDiff_norm_sq ℝ).contDiffAt
  exact ((contDiffAt_const (c:=T^2)).div hn
    (show ‖x‖^2 ≠ 0 by positivity)).smul contDiffAt_id

end Inversion

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
