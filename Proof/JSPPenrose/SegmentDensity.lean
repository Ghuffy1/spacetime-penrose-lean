import JSPPenrose.CompactParameterIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Smooth compact densities on pairs of endpoints and their signed displacement weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

structure Density where
  fn : E × E → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn

theorem smooth_partial {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : I) :
    ContDiff ℝ ∞ (∂ₑ i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem direction_sum (x : E) : (∑ i, x i • spatialDirection i) = x := by
  ext j
  simp [spatialDirection,Pi.single_apply]

theorem smooth_component (i : I) : ContDiff ℝ ∞ (fun x : E => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

namespace Density

instance : CoeFun Density (fun _ => E × E → ℝ) := ⟨Density.fn⟩

theorem diff (D : Density) : Differentiable ℝ D.fn := D.smooth.differentiable (by simp)

def flip (D : Density) : Density where
  fn p := D p.swap
  smooth := D.smooth.comp (contDiff_snd.prodMk contDiff_fst : ContDiff ℝ ∞ (Prod.swap : E × E → E × E))
  compact := D.compact.comp_homeomorph (Homeomorph.prodComm _ _)

def tangent (D : Density) (v : E × E) : Density where
  fn p := fderiv ℝ D.fn p v
  smooth := (D.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := D.compact.fderiv_apply ℝ v

def dx (D : Density) (i : I) : Density := D.tangent (spatialDirection i,0)

def dz (D : Density) (i : I) : Density := D.tangent (0,spatialDirection i)

def vel (D : Density) (i : I) : Density where
  fn p := (p.2 i - p.1 i) * D p
  smooth := ((smooth_component i |>.comp contDiff_snd).sub
    (smooth_component i |>.comp contDiff_fst)).mul D.smooth
  compact := by
    refine HasCompactSupport.intro (K := tsupport D.fn) D.compact ?_
    intro p hp
    exact mul_eq_zero_of_right _ (by by_contra h; exact hp (subset_tsupport D.fn h))

theorem vel_comm (D : Density) (i j : I) : (D.vel i).vel j = (D.vel j).vel i := by
  have ext : ∀ a b : Density, a.fn = b.fn → a = b := by rintro ⟨⟩ ⟨⟩ rfl; rfl
  apply ext
  funext p
  simp only [vel]
  ring

theorem first_support (D : Density) :
    IsCompact (Prod.fst '' tsupport D.fn) := D.compact.image continuous_fst

theorem vanishes (D : Density) {x : E} (h : x ∉ Prod.fst '' tsupport D.fn) (z : E) :
    D (x,z) = 0 := by
  by_contra hd
  exact h ⟨(x,z),subset_tsupport D.fn hd,rfl⟩

theorem dz_vel (D : Density) (i : I) (p : E × E) :
    (D.vel i).dz i p = D p + (p.2 i - p.1 i) * D.dz i p := by
  let L : (E × E) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)
  change fderiv ℝ (⇑L * D.fn) p (0,spatialDirection i) =
    D p + L p * fderiv ℝ D.fn p (0,spatialDirection i)
  rw [(L.hasFDerivAt.mul (D.diff p).hasFDerivAt).fderiv]
  have hl : L (0,spatialDirection i) = 1 := by
    change (spatialDirection i - (0:E)) i = _
    simp [spatialDirection]
  simp [hl,mul_comm,add_comm]

end Density

end JSPPenrose.RestCorrection
