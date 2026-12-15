import JSPPenrose.SurfaceGroundState
import JSPPenrose.StabilityDivergenceGreen

/-!
The integrated square identity associated with a positive surface ground
state. The integration uses the actual induced metric and area measure.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceGroundStateEnergyInstance0 : MeasurableSpace M := borel M
local instance surfaceGroundStateEnergyInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceGroundStateEnergyInstance2 : MeasurableSpace S := borel S
local instance surfaceGroundStateEnergyInstance3 : BorelSpace S := ⟨rfl⟩

def surfaceQuadraticEnergy (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential test : S → ℝ) : ℝ :=
  ∫ point, surface.inducedMetric data point (surface.surfaceGradient data test point)
    (surface.surfaceGradient data test point) + potential point * test point ^ 2
      ∂surface.inducedAreaMeasure data

theorem integral_groundState_square (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (test : S → ℝ)
    (hpotential : Continuous potential)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    surface.surfaceQuadraticEnergy data potential test =
      (∫ point, (potential point + surface.surfaceDivergence data field point -
        surface.inducedMetric data point (field point) (field point)) * test point ^ 2
          ∂surface.inducedAreaMeasure data) +
      ∫ point, surface.inducedMetric data point
        (surface.surfaceGradient data test point + test point • field point)
        (surface.surfaceGradient data test point + test point • field point)
          ∂surface.inducedAreaMeasure data := by
  let gradient := surface.surfaceGradient data test
  let square : S → ℝ := fun point => surface.inducedMetric data point
    (gradient point + test point • field point) (gradient point + test point • field point)
  let cross : S → ℝ := fun point => test point * mvfderiv (I := 𝓡 2) test point (field point)
  let divergenceTerm : S → ℝ := fun point => test point ^ 2 * surface.surfaceDivergence data field point
  have hgradient : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (gradient point)) :=
    fun point => surface.surfaceGradient_smoothAt data (htest.contMDiffAt (x := point))
  have hsum := hgradient.add_section (htest.smul_section hfield)
  have hsquare : Integrable square (surface.inducedAreaMeasure data) := by
    apply surface.continuous_integrable_inducedArea data
    exact (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ square from fun point =>
      surface.contMDiffAt_inducedMetric_apply data (hsum.contMDiffAt (x := point))
        (hsum.contMDiffAt (x := point))).continuous
  have hdirection : Continuous (fun point => mvfderiv (I := 𝓡 2) test point (field point)) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      htest.contMDiffAt.mvfderiv hfield.contMDiffAt (by simp)).continuous
  have hcross : Integrable cross (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (htest.continuous.mul hdirection)
  have hdivergence : Continuous (surface.surfaceDivergence data field) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      surface.surfaceDivergence_smoothAt data hfield.contMDiffAt).continuous
  have hdivergenceTerm : Integrable divergenceTerm (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data ((htest.continuous.pow 2).mul hdivergence)
  have hfieldNorm : Continuous (fun point => surface.inducedMetric data point (field point) (field point)) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt).continuous
  have hweight : Integrable (fun point => (potential point + surface.surfaceDivergence data field point -
      surface.inducedMetric data point (field point) (field point)) * test point ^ 2)
      (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data
      (((hpotential.add hdivergence).sub hfieldNorm).mul (htest.continuous.pow 2))
  have hpointwise (point : S) :
      surface.inducedMetric data point (gradient point) (gradient point) +
          potential point * test point ^ 2 =
        (potential point + surface.surfaceDivergence data field point -
          surface.inducedMetric data point (field point) (field point)) * test point ^ 2 +
        square point - 2 * cross point - divergenceTerm point := by
    let : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    have hpair : mvfderiv (I := 𝓡 2) test point (field point) =
        inner ℝ (gradient point) (field point) := (surface.surfaceGradient_pairing data test point _).symm
    change inner ℝ (gradient point) (gradient point) + potential point * test point ^ 2 = _
    dsimp only [square, cross, divergenceTerm]
    rw [hpair]
    change _ = (potential point + surface.surfaceDivergence data field point -
        inner ℝ (field point) (field point)) * test point ^ 2 +
      inner ℝ (gradient point + test point • field point) (gradient point + test point • field point) -
        2 * (test point * inner ℝ (gradient point) (field point)) -
        test point ^ 2 * surface.surfaceDivergence data field point
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_comm (field point) (gradient point)]
    ring
  have hzero := surface.integral_square_mul_surfaceDivergence data field test hfield htest
  change (∫ point, divergenceTerm point ∂surface.inducedAreaMeasure data) =
    -2 * ∫ point, cross point ∂surface.inducedAreaMeasure data at hzero
  change (∫ point, surface.inducedMetric data point (gradient point) (gradient point) +
    potential point * test point ^ 2 ∂surface.inducedAreaMeasure data) = _
  simp_rw [hpointwise]
  erw [integral_sub ((hweight.add hsquare).sub (hcross.const_mul 2)) hdivergenceTerm,
    integral_sub (hweight.add hsquare) (hcross.const_mul 2), integral_add hweight hsquare,
    integral_const_mul, hzero]
  change _ = (∫ point, (potential point + surface.surfaceDivergence data field point -
      surface.inducedMetric data point (field point) (field point)) * test point ^ 2
        ∂surface.inducedAreaMeasure data) + ∫ point, square point ∂surface.inducedAreaMeasure data
  ring

theorem surfaceQuadraticEnergy_ge_of_groundState (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (drift : SurfaceVectorField S)
    (groundState test : S → ℝ) (eigenvalue : ℝ)
    (hpotential : Continuous potential)
    (hdrift : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (drift point)))
    (hgroundState : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ groundState)
    (hpositive : ∀ point, 0 < groundState point)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test)
    (hequation : ∀ point, surface.surfaceDriftOperator data potential drift groundState point =
      eigenvalue * groundState point) :
    eigenvalue * (∫ point, test point ^ 2 ∂surface.inducedAreaMeasure data) ≤
      surface.surfaceQuadraticEnergy data potential test := by
  let field := surface.surfaceGroundStateDrift data drift groundState
  have hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)) :=
    hdrift.sub_section (fun point => surface.surfaceLogarithmicGradient_smoothAt data
      (hgroundState.contMDiffAt (x := point)) (hpositive point).ne')
  have hidentity (point : S) : potential point + surface.surfaceDivergence data field point -
      surface.inducedMetric data point (field point) (field point) = eigenvalue :=
    surface.surfaceGroundStateDrift_of_eigenfunction data potential drift groundState eigenvalue point
      hgroundState.contMDiffAt (hpositive point) hdrift.contMDiffAt (hequation point)
  rw [surface.integral_groundState_square data potential field test hpotential hfield htest]
  simp_rw [hidentity]
  rw [integral_const_mul]
  apply le_add_of_nonneg_right
  apply integral_nonneg
  intro point
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  exact real_inner_self_nonneg (x := (surface.surfaceGradient data test point + test point • field point : SurfaceTangent point))

end

end JSPPenrose.EmbeddedSurface
