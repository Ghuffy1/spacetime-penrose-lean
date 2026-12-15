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

local instance BrayHalfAxisMeas : MeasurableSpace M := borel M
local instance BrayHalfAxisBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Axis
variable {L₀ : ℝ}


def val (T : ℝ) (i : Fin 3) (x : SpatialPoint) := x i / T

def normal (i : Fin 3) : SpatialPoint →L[ℝ] ℝ := EuclideanSpace.proj i

def linear (i : Fin 3) : SpatialPoint →L[ℝ] SpatialPoint :=
  ContinuousLinearMap.id ℝ SpatialPoint - ((2:ℝ) • (normal i)).smulRight (spatialDirection i)

theorem lin_apply (i : Fin 3) (x : SpatialPoint) :
    linear i x = x - (2*x i) • spatialDirection i := rfl

theorem lin_inner (i : Fin 3) (x y : SpatialPoint) : ⟪linear i x,linear i y⟫ = ⟪x,y⟫ := by
  rw [lin_apply,lin_apply,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
  simp [spatialDirection,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
  ring

def refl (T : ℝ) (i : Fin 3) (x : SpatialPoint) :=
  linear i x + (if 0 < val T i x then 2*T else -2*T) • spatialDirection i

theorem self (T : ℝ) (i : Fin 3) (x : SpatialPoint) :
    refl T i x i = (if 0 < val T i x then 2*T else -2*T) - x i := by
  rw [refl,lin_apply]
  split_ifs <;> simp [spatialDirection] <;> ring

theorem other (h : j ≠ i) (T : ℝ) (x : SpatialPoint) :
    refl T i x j = x j := by
  rw [refl,lin_apply]
  split_ifs <;> simp [spatialDirection,h]

theorem mirror (hT : 0 < T) (i : Fin 3) (x : SpatialPoint) :
    val T i (refl T i x) = turn (val T i x) := by
  unfold turn
  rw [val,self]
  split_ifs <;> unfold val <;> field_simp

theorem width (hT : 0 < T) (hx : 1/2 ≤ |val T i x|) : T/2 ≤ ‖x‖ := by
  rw [val,abs_div,abs_of_pos hT,le_div_iff₀ hT] at hx
  have hh : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  linarith

theorem flipback (h : wallBand a) : turn (turn a) = a := by
  unfold turn
  have hh := abs_lt.mp h.2
  split_ifs <;> linarith

theorem fixed (hT : 0 < T) (hx : |val T i x| = 1) : refl T i x = x := by
  ext j
  by_cases he : j = i
  · subst j
    have hh : turn (val T i x) = val T i x := by
      unfold turn
      rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp hx with h|h <;> rw [h] <;> norm_num
    exact (div_left_inj₀ hT.ne').mp ((mirror hT i x).trans hh)
  exact other he T x

theorem involutive (hT : 0 < T) (hx : wallBand (val T i x)) :
    refl T i (refl T i x) = x := by
  ext j
  by_cases he : j = i
  · subst j
    apply (div_left_inj₀ hT.ne').mp
    change val T i _ = val T i _
    rw [mirror hT,mirror hT,flipback hx]
  rw [other he,other he]

theorem commute (hij : i ≠ j) (T : ℝ) (x : SpatialPoint) :
    refl T i (refl T j x) = refl T j (refl T i x) := by
  ext k
  by_cases h₁ : k = i
  · subst k
    rw [other hij T (refl T i x),self,self]
    unfold val
    simp only [other hij]
  by_cases h₂ : k = j
  · subst k
    rw [other h₁,self,self]
    unfold val
    simp only [other h₁]
  rw [other h₁,other h₂,other h₂,other h₁]

end Axis

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
