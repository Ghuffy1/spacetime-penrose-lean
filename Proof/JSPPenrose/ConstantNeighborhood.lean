import JSPPenrose.LocalConstraintIdentity
import JSPPenrose.LocalBoundaryIdentity
import JSPPenrose.ConformalEnergyMargin
import JSPPenrose.AffineScalarDifferential
import JSPPenrose.ExhaustionCurvatureBound

/-! A locally constant conformal factor preserves strict energy and the signs of boundary expansions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open FiberBundle
variable {D : SmoothInitialData M} {p : M}

open FixedProfileJet.ExhaustionData
variable {a : ℝ}

theorem constant_derivatives (data : SmoothInitialData M) (hu : u =ᶠ[𝓝 p] fun _ => a) :
    data.gradient u p = 0 ∧ data.laplacian u p = 0 := by
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) (fun _ : M => (0:ℝ)) := contMDiff_const
  rw [data.gradient_eq_of_eventuallyEq hu,data.laplacian_eq_of_eventuallyEq hu contMDiffAt_const]
  constructor
  · simpa using data.gradient_affine (point := p) (hs.mdifferentiableAt (by simp)) a 0
  · simpa using data.laplacian_affine _ hs a 0 p

theorem constant_strict (h : SameNear data D p) (hu : u =ᶠ[𝓝 p] fun _ => a)
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) u) (hp : ∀ z, 0 < u z)
    (he : 0 < constraintMargin D p) : 0 < constraintMargin (data.conformal u hs hp) p := by
  obtain ⟨hg,hl⟩ := constant_derivatives data hu
  have hc : data.covectorNorm p 0 = 0 := by
    simpa using data.covectorNorm_smul p 0 0
  have ht := data.conformal_energyMargin_lowerBound u hs hp p
  rw [hg,hl,map_zero,hc,add_zero,mul_zero,sub_zero,h.constraints.1,h.constraints.2] at ht
  exact pos_of_mul_pos_right ((mul_pos (hp p) he).trans_le ht) (pow_nonneg (hp p).le _)

theorem constant_trapped {z : BoundaryPoint M} (h : SameNear data D z.val)
    (hu : u =ᶠ[𝓝 z.val] fun _ => a)
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) u) (hp : ∀ y, 0 < u y)
    {s : HorizonSign} (he : D.boundaryUnitNormal.nullExpansion s z < 0) :
    (data.conformal u hs hp).boundaryUnitNormal.nullExpansion s z < 0 := by
  apply neg_of_mul_neg_right _ (pow_nonneg (hp z.val).le 3)
  rw [data.conformal_boundaryNullExpansion_weighted,h.expansion,
    ← data.gradient_pairing,(constant_derivatives data hu).1,map_zero,
    zero_apply,mul_zero,add_zero]
  exact mul_neg_of_pos_of_neg (hp _) he

end JSPPenrose.RestCorrection
