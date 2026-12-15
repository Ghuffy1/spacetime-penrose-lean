import JSPPenrose.EndLapseProfile

/-! Volume and lapse factors of the stationary equation in divergence form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

open RestCorrection
variable {u : ℝ} {v : E} {m : ℝ}

open scoped Matrix.Norms.Elementwise
local notation "C" => AsymptoticEnd.toSmoothCoordinateChart e

lemma density_rates (h : e.HasRequiredDecay d) :
    Falloff ((C).volumeDensity d) 1 := by
  have he (i j : SpatialIndex) : ContDiff ℝ 1 (fun M : CovariantTensor => M i j) := by
    let L : CovariantTensor →ₗ[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.contDiff
  have hd : ContDiff ℝ 1 (fun M : CovariantTensor => M.det) := by
    classical
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun _ _ =>
      contDiff_const.mul (contDiff_prod fun _ _ => he _ _)
  have hs := (matrix_rates h).comp (hd.contDiffAt.sqrt (by simp))
  rw [Matrix.det_one,Real.sqrt_one] at hs
  exact hs

lemma Falloff.mul {f h : E → ℝ} {a b : ℝ} (A : Falloff f a) (B : Falloff h b) :
    Falloff (fun y => f y * h y) (a * b) :=
  (A.prod B).comp ((contDiff_fst.mul contDiff_snd).contDiffAt)

lemma Falloff.div {f h : E → ℝ} {a b : ℝ} (A : Falloff f a) (B : Falloff h b) (hb : b ≠ 0) :
    Falloff (fun y => f y / h y) (a / b) :=
  (A.prod B).comp (contDiffAt_fst.div contDiffAt_snd hb)

lemma Falloff.smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {h : E → F} {a : ℝ} {b : F} (A : Falloff f a) (B : Falloff h b) :
    Falloff (fun y => f y • h y) (a • b) :=
  (A.prod B).comp ((contDiff_fst.smul contDiff_snd).contDiffAt)

lemma constant_rate (a : ℝ) : Falloff (fun _ => a) a := by
  constructor
  · exact Eventually.of_forall fun _ => differentiableAt_const _
  · simp only [sub_self,norm_zero,mul_zero]
    exact tendsto_const_nhds
  · simp only [fderiv_const_apply,norm_zero,mul_zero]
    exact tendsto_const_nhds

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
