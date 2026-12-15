module

public import JSPPenrose.BoundaryNeumannMaximum
public import JSPPenrose.ScalarMinimum
public import JSPPenrose.EndEscape

/-!
Smooth drift-harmonic functions with homogeneous Neumann data and zero
limit at infinity vanish. The normalized-gradient drift gives the same
conclusion for the homogeneous scalar equation used in continuation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [PreconnectedSpace M]

theorem nonpos_of_driftSubharmonic_neumann_tendsto [NoncompactSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (hneumann : ∀ center : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0)
    (hlimit : Tendsto function (cocompact M) (𝓝 0)) :
    ∀ point, function point ≤ 0 := by
  intro point
  by_contra hnonpos
  have hpositive : 0 < function point := lt_of_not_ge hnonpos
  obtain ⟨maximum, hmaximal, _⟩ := exists_negative_global_minimum
    (fun other => -function other) hsmooth.continuous.neg
    (by simpa only [neg_zero] using hlimit.neg) point (neg_neg_of_pos hpositive)
  have hmaximum : ∀ other, function other ≤ function maximum := by
    intro other
    exact neg_le_neg_iff.mp (hmaximal (mem_univ other))
  have hconstant := data.strong_maximum_principle_with_neumann_at_maximum function hsmooth
    vector bound hboundContinuous hbound hsubharmonic maximum hmaximum (fun center _ => hneumann center)
  have hconstantFunction : function = fun _ => function maximum := funext hconstant
  have hconstantLimit : Tendsto (fun _ : M => function maximum) (cocompact M) (𝓝 0) := by
    rwa [hconstantFunction] at hlimit
  have hzero : function maximum = 0 := tendsto_nhds_unique tendsto_const_nhds hconstantLimit
  have hboundPoint := hmaximum point
  rw [hzero] at hboundPoint
  linarith

theorem zero_of_driftHarmonic_neumann_tendsto [NoncompactSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M, data.driftLaplacian vector function point = 0)
    (hneumann : ∀ center : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0)
    (hlimit : Tendsto function (cocompact M) (𝓝 0)) :
    ∀ point, function point = 0 := by
  have hnonpos := data.nonpos_of_driftSubharmonic_neumann_tendsto function hsmooth vector bound
    hboundContinuous hbound (fun point hpoint => (hequation point hpoint).ge) hneumann hlimit
  have hnegative (point : M) : data.driftLaplacian vector (fun other => -function other) point =
      -data.driftLaplacian vector function point := by
    have hlap : data.laplacian (fun other => -function other) point =
        -data.laplacian function point := by
      simpa only [zero_add, neg_one_mul] using data.laplacian_affine function hsmooth 0 (-1) point
    simp only [driftLaplacian, hlap, mvfderiv_fun_neg, neg_apply]
    ring
  have hnonnegative := data.nonpos_of_driftSubharmonic_neumann_tendsto
    (fun other => -function other) hsmooth.neg vector bound hboundContinuous hbound
    (fun point hpoint => by rw [hnegative, hequation point hpoint, neg_zero])
    (fun center => by rw [mvfderiv_fun_neg, neg_apply, hneumann center, neg_zero])
    (by simpa only [neg_zero] using hlimit.neg)
  exact fun point => le_antisymm (hnonpos point) (neg_nonpos.mp (hnonnegative point))

theorem zero_of_homogeneous_gradient_neumann_tendsto [NoncompactSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (coefficient : M → ℝ) (hcoefficient : Continuous coefficient)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M,
      -data.laplacian function point =
        coefficient point * data.tangentNorm point (data.gradient function point))
    (hneumann : ∀ center : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0)
    (hlimit : Tendsto function (cocompact M) (𝓝 0)) :
    ∀ point, function point = 0 := by
  apply data.zero_of_driftHarmonic_neumann_tendsto function hsmooth
    (data.gradientDrift coefficient function) (fun point => |coefficient point|)
    hcoefficient.abs (data.gradientDrift_norm_le coefficient function) ?_ hneumann hlimit
  intro point hpoint
  rw [data.gradientDrift_operator]
  linarith [hequation point hpoint]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Set
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem noncompactSpace_of_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) : NoncompactSpace M := by
  refine ⟨?_⟩
  intro hcompact
  obtain ⟨radius, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcompact
  obtain ⟨point, hpoint⟩ := NormedSpace.exists_lt_norm ℝ SpatialPoint radius
  exact havoids point hpoint (mem_univ _)

end

end JSPPenrose.AsymptoticEnd

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [PreconnectedSpace M]

theorem zero_of_homogeneous_gradient_neumann_on_end (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (coefficient : M → ℝ) (hcoefficient : Continuous coefficient)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M,
      -data.laplacian function point =
        coefficient point * data.tangentNorm point (data.gradient function point))
    (hneumann : ∀ center : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0)
    (hlimit : Tendsto function (cocompact M) (𝓝 0)) :
    ∀ point, function point = 0 := by
  let : NoncompactSpace M := endChart.noncompactSpace_of_decay data hdecay
  exact data.zero_of_homogeneous_gradient_neumann_tendsto
    function hsmooth coefficient hcoefficient hequation hneumann hlimit

end

end JSPPenrose.SmoothInitialData
