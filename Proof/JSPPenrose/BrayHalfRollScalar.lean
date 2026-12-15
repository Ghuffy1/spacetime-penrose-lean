import JSPPenrose.BrayHalfRollSecond
import JSPPenrose.SeamJetEnergy

/-! Separation of the normal acceleration term in scalar curvature. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0

def regularScalar (G : TensorField) (x : SpatialPoint) (d : ℝ) :=
  metricScalarCurvatureJet (G x) (first G d x) (second G d x)

def trace (G : TensorField) (x : SpatialPoint) :=
  fullNormalTrace (G x) (tensorPartialDerivative 0 G x)

theorem regular_identity (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0) :
    regularScalar G x 1 = coordinateScalarCurvature G x := by
  rw [coordinateScalarCurvature_eq_metricJet hG hd]
  unfold regularScalar
  congr 1
  · funext i
    simp [first,scale]
  funext i j
  simp [second,scale]

theorem scalar_exact (h : ContDiff ℝ ∞ φ) (hG : ContDiffAt ℝ ∞ G (retime φ x))
    (hs : (G (retime φ x)).IsSymm) (hd : (G (retime φ x)).det ≠ 0)
    (he : A =ᶠ[𝓝 x] G ∘ retime φ) :
    coordinateScalarCurvature A x =
      regularScalar G (retime φ x) (deriv φ (x 0)) -
        deriv (deriv φ) (x 0) * trace G (retime φ x) := by
  have ha := (hG.comp x (retime_smooth h).contDiffAt).congr_of_eventuallyEq he
  have h₀ : A x = G (retime φ x) := he.eq_of_nhds
  have h₁ : (fun i => tensorPartialDerivative i A x) =
      first G (deriv φ (x 0)) (retime φ x) :=
    funext fun i => (partial_germ he i).eq_of_nhds.trans
      (field_chain h (hG.differentiableAt (by simp)) i)
  have h₂ : (fun i j => tensorPartialDerivative i (tensorPartialDerivative j A) x) =
      fun i j => second G (deriv φ (x 0)) (retime φ x) i j +
        normalSecondJet (tensorPartialDerivative 0 G (retime φ x))
          (deriv (deriv φ) (x 0)) i j :=
    funext fun i => funext fun j => (partial_germ (partial_germ he j) i).eq_of_nhds.trans
      (chain_second h hG i j)
  rw [coordinateScalarCurvature_eq_metricJet ha (h₀.symm ▸ hd),h₀,h₁,h₂,
    metricScalarCurvatureJet_normal_second _ hs]
  rfl

theorem scale_continuous (i : SpatialIndex) : Continuous (fun d => scale d i) := by
  by_cases h : i = 0 <;> simp [scale,h] <;> fun_prop

variable {X : Type*} [TopologicalSpace X] {Y : X → SpatialPoint} {V : X → ℝ} {p : X}

theorem inverse_cont (h : ContDiffAt ℝ ∞ G (Y p)) (hd : (G (Y p)).det ≠ 0)
    (hy : ContinuousAt Y p) : ContinuousAt (fun q => (G (Y q))⁻¹) p := by
  apply (continuousAt_matrix_inv _ ?_).comp (h.continuousAt.comp hy)
  simpa only [Ring.inverse_eq_inv',comp_apply] using continuousAt_inv₀ hd

theorem regular_cont (h : ContDiffAt ℝ ∞ G (Y p)) (hd : (G (Y p)).det ≠ 0)
    (hy : ContinuousAt Y p) (hv : ContinuousAt V p) :
    ContinuousAt (fun q => regularScalar G (Y q) (V q)) p := by
  apply seamScalar (inverse_cont h hd hy)
  · apply continuousAt_pi.mpr
    intro i
    exact ((scale_continuous i).continuousAt.comp hv).smul
      ((partial_smooth h i).continuousAt.comp hy)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact ((scale_continuous j).continuousAt.comp hv).smul
    (((scale_continuous i).continuousAt.comp hv).smul
      ((partial_smooth (partial_smooth h j) i).continuousAt.comp hy))

theorem trace_cont (h : ContDiffAt ℝ ∞ G (Y p)) (hd : (G (Y p)).det ≠ 0)
    (hy : ContinuousAt Y p) : ContinuousAt (fun q => trace G (Y q)) p := by
  have hi := inverse_cont h hd hy
  have h₁ : ContinuousAt (fun q => tensorPartialDerivative 0 G (Y q)) p :=
    (partial_smooth h 0).continuousAt.comp hy
  unfold trace fullNormalTrace
  refine seamJetSum fun i => seamJetSum fun j => ?_
  exact (((seamEntry hi 0 0).mul (seamEntry hi i j)).sub
    ((seamEntry hi 0 i).mul (seamEntry hi 0 j))).mul (seamEntry h₁ i j)
end JSPPenrose.BrayHalf.Rounding
