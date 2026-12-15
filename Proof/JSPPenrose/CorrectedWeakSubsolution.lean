module

public import JSPPenrose.MorreyBoundedCorrector
public import JSPPenrose.DeGiorgiSupersolutionForcing
public import Mathlib.Tactic.Abel

/-! Subtracting the actual Dirichlet correction removes the scalar source from a weak subsolution. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

private theorem vectorOfClasses_add
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (first second : Fin dimension → L2D region) :
    vectorOfClasses (fun index => first index + second index) =
      vectorOfClasses first + vectorOfClasses second := by
  change (H1Graph.lpPiLpEquiv (volume.restrict region)).symm
    (WithLp.toLp 2 first + WithLp.toLp 2 second) = _
  exact map_add _ _ _

private theorem vectorOfClasses_h1Equiv
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (graph : H1Graph volume region) :
    vectorOfClasses (fun index => (H1Graph.h1Equiv region graph) index.succ) =
      H1Graph.gradL graph := by
  have h := congrArg H1Graph.gradL ((H1Graph.h1Equiv region).symm_apply_apply graph)
  simpa only [H1Graph.h1Equiv_symm_apply, H1Graph.gradL_mk, vectorOfClasses] using h

private theorem inner_testGraph_eq
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (field : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (test : EllipticPdes.testFunctions region) :
    inner ℝ field (H1Graph.gradL (H1Graph.testGraphₗ volume region test)) =
      ∫ point in region, inner ℝ (field point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [H1Graph.coeFn_gradL_testGraphₗ test] with point hpoint
  rw [hpoint]

theorem corrected_subsolution_data
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (measure : Measure (EuclideanSpace ℝ (Fin 3)))
    (habsolutelyContinuous : measure ≪ volume.restrict (ball center radius))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point)
    (hsubsolution : ∀ test : EllipticPdes.testFunctions (ball center radius),
      (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
      (∫ point in ball center radius, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
          ∫ point, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure)
    (corrector : H1Graph.H01 volume (ball center radius))
    (hcorrector : ∀ test : H1Graph.H01 volume (ball center radius),
      (∫ point in ball center radius,
        inner ℝ (coefficient point (H1Graph.gradL corrector.val point))
          (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure)
    (ceiling : ℝ)
    (hupper : ∀ᵐ point ∂volume.restrict (ball center radius), graph 0 point ≤ ceiling)
    (hnonnegative : ∀ᵐ point ∂volume.restrict (ball center radius),
      0 ≤ H1Graph.fnL corrector.val point) :
    ∃ corrected : H1amb (ball center radius),
      corrected ∈ W12 (ball center radius) ∧
      (corrected 0 =ᵐ[volume.restrict (ball center radius)] fun point =>
        ceiling - graph 0 point + H1Graph.fnL corrector.val point) ∧
      (∀ᵐ point ∂volume.restrict (ball center radius), 0 ≤ corrected 0 point) ∧
      ∃ correctedFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)),
        (correctedFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
          coefficient point (vectorOfClasses (fun index => corrected index.succ) point) - forcing point) ∧
        (∀ test : EllipticPdes.testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
          0 ≤ ∫ point in ball center radius, inner ℝ (correctedFlux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let coordinateCorrector := H1Graph.h1Equiv (ball center radius) corrector.val
  let corrected := affineGraph graph (-1) ceiling + coordinateCorrector
  have hcoordinateCorrector : coordinateCorrector ∈ W12 (ball center radius) :=
    (H1Graph.h1Equiv_mem_W12_iff corrector.val).mpr (H1Graph.H01_le_W12 corrector.property)
  have hcorrected : corrected ∈ W12 (ball center radius) :=
    (W12 (ball center radius)).add_mem
      (affineGraph_mem_W12 isOpen_ball hgraph (-1) ceiling) hcoordinateCorrector
  have hvalue : (corrected 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball center radius)] fun point =>
        ceiling - graph 0 point + H1Graph.fnL corrector.val point := by
    filter_upwards [Lp.coeFn_add ((affineGraph graph (-1) ceiling) 0) (coordinateCorrector 0),
      affineGraph_zero_ae graph (-1) ceiling] with point hadd hpoint
    change (affineGraph graph (-1) ceiling 0 + coordinateCorrector 0 : L2D (ball center radius)) point = _
    rw [hadd, Pi.add_apply, hpoint]
    change (-1 : ℝ) * graph 0 point + ceiling + H1Graph.fnL corrector.val point = _
    ring
  have hgradient : vectorOfClasses (fun index => corrected index.succ) =
      (-1 : ℝ) • vectorOfClasses (fun index => graph index.succ) + H1Graph.gradL corrector.val := by
    simp only [corrected, PiLp.add_apply, affineGraph_successor, vectorOfClasses_add,
      DeGiorgi.vectorOfClasses_smul, coordinateCorrector, vectorOfClasses_h1Equiv]
  let correctorFlux := BoundedL2Multiplier.field coefficient hmeasurable coefficientBound
    hcoefficientBound (H1Graph.gradL corrector.val)
  let correctedFlux := correctorFlux - flux
  refine ⟨corrected, hcorrected, hvalue, ?_, correctedFlux, ?_, ?_⟩
  · filter_upwards [hvalue, hupper, hnonnegative] with point hvaluePoint hupperPoint hpositivePoint
    rw [hvaluePoint]
    linarith
  · rw [hgradient]
    filter_upwards [Lp.coeFn_sub correctorFlux flux,
      BoundedL2Multiplier.field_ae coefficient hmeasurable coefficientBound hcoefficientBound
        (H1Graph.gradL corrector.val), hflux,
      Lp.coeFn_add ((-1 : ℝ) • vectorOfClasses (fun index => graph index.succ))
        (H1Graph.gradL corrector.val),
      Lp.coeFn_smul (-1 : ℝ) (vectorOfClasses (fun index => graph index.succ))]
      with point hsub hcorrectorPoint hfluxPoint hadd hnegative
    change (correctorFlux - flux) point = _
    rw [hsub, Pi.sub_apply, hcorrectorPoint, hfluxPoint, hadd, Pi.add_apply, hnegative, Pi.smul_apply]
    simp only [map_add, neg_smul, one_smul, map_neg]
    abel
  · intro test htest
    let generalTest : H1Graph.H01 volume (ball center radius) :=
      ⟨H1Graph.testGraphₗ volume (ball center radius) test, H1Graph.testGraphₗ_mem_H01 test⟩
    have htestIdentity : inner ℝ correctorFlux (H1Graph.gradL generalTest.val) =
        ∫ point, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure := by
      change inner ℝ (BoundedL2Multiplier.field coefficient hmeasurable coefficientBound
        hcoefficientBound (H1Graph.gradL corrector.val)) (H1Graph.gradL generalTest.val) = _
      rw [L2.inner_def]
      calc
        _ = ∫ point in ball center radius,
            inner ℝ (coefficient point (H1Graph.gradL corrector.val point))
              (H1Graph.gradL generalTest.val point) := by
          apply integral_congr_ae
          filter_upwards [BoundedL2Multiplier.field_ae coefficient hmeasurable coefficientBound
            hcoefficientBound (H1Graph.gradL corrector.val)] with point hpoint
          rw [hpoint]
        _ = ∫ point, H1Graph.fnL generalTest.val point ∂measure := hcorrector generalTest
        _ = _ := integral_congr_ae
          (habsolutelyContinuous.ae_le (H1Graph.coeFn_fnL_testGraphₗ test))
    rw [← inner_testGraph_eq, show correctedFlux = correctorFlux - flux from rfl, inner_sub_left,
      htestIdentity, inner_testGraph_eq]
    linarith only [hsubsolution test htest]

end

end JSPPenrose
