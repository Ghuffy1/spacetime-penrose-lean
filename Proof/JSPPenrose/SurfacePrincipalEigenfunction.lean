import JSPPenrose.SurfaceStrongResolvent
import JSPPenrose.SurfacePotentialShift

/-!
Every smooth intrinsic drift operator on a connected nonempty compact
embedded surface has a smooth strictly positive eigenfunction. The compact
resolvent eigenvector becomes a zero-source variational solution after an
actual scalar potential shift, which supplies its smoothness.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]

local instance surfacePrincipalEigenfunctionInstance0 : MeasurableSpace M := borel M
local instance surfacePrincipalEigenfunctionInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfacePrincipalEigenfunctionInstance2 : MeasurableSpace S := borel S
local instance surfacePrincipalEigenfunctionInstance3 : BorelSpace S := ⟨rfl⟩

local instance surfacePrincipalEigenfunctionFinite (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    IsFiniteMeasure (surface.inducedAreaMeasure data) :=
  ⟨surface.inducedAreaMeasure_univ_lt_top data⟩

theorem exists_smooth_positive_surface_drift_eigenfunction
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ eigenvalue : ℝ, ∃ function : C(S, ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function ∧ (∀ point, 0 < function point) ∧
        ∀ point, surface.surfaceDriftOperator data potential field function point =
          eigenvalue * function point := by
  obtain ⟨threshold, hthreshold⟩ := H1.exists_strong_positive_compact_surface_resolvent
    surface data potential hpotential field hfield
  obtain ⟨resolvent, continuousResolvent, _hcompact, hcompactContinuous, hequation,
    _hunique, hrepresentative, _hsmoothInputs, hstrong⟩ := hthreshold threshold le_rfl
  obtain ⟨radius, hradius, function, hpositive, heigen⟩ :=
    PositiveCompactOperator.exists_positive_eigenfunction continuousResolvent hcompactContinuous hstrong
  let source := ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ function
  let value : H1 surface data := radius⁻¹ • resolvent source
  let eigenvalue := radius⁻¹ - threshold
  have hvalueRepresentative : (function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      H1.valueMap surface data value := by
    have hscaled := Lp.coeFn_smul radius⁻¹ (H1.valueMap surface data (resolvent source))
    have hsame := hrepresentative function
    filter_upwards [hscaled, hsame] with point hscaledPoint hsamePoint
    change function point = H1.valueMap surface data (radius⁻¹ • resolvent source) point
    rw [map_smul, hscaledPoint]
    have heigenPoint := congrArg (fun f : C(S, ℝ) => f point) heigen
    change continuousResolvent function point = radius * function point at heigenPoint
    change continuousResolvent function point = H1.valueMap surface data (resolvent source) point at hsamePoint
    change function point = radius⁻¹ * H1.valueMap surface data (resolvent source) point
    rw [← hsamePoint, heigenPoint]
    rw [← mul_assoc, inv_mul_cancel₀ hradius.ne', one_mul]
  have hvalueClass : H1.valueMap surface data value = source := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans hvalueRepresentative.symm
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) function).symm
  have hscaledEquation (test : H1 surface data) :
      H1.shiftedDriftForm surface data potential hpotential.continuous field hfield threshold value test =
        radius⁻¹ * inner ℝ source (H1.valueMap surface data test) := by
    change H1.shiftedDriftForm surface data potential hpotential.continuous field hfield threshold
      (radius⁻¹ • resolvent source) test = _
    rw [map_smul]
    change radius⁻¹ * H1.shiftedDriftForm surface data potential hpotential.continuous
      field hfield threshold (resolvent source) test = _
    rw [hequation]
  have hshiftPotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => potential point - eigenvalue) := hpotential.sub contMDiff_const
  have hzeroEquation (test : H1 surface data) :
      H1.shiftedDriftForm surface data (fun point => potential point - eigenvalue)
        hshiftPotential.continuous field hfield 0 value test =
          inner ℝ (0 : Lp ℝ 2 (surface.inducedAreaMeasure data)) (H1.valueMap surface data test) := by
    rw [H1.shiftedDriftForm_sub_const surface data potential hpotential.continuous field hfield
      eigenvalue threshold value test, hscaledEquation, hvalueClass, inner_zero_left]
    dsimp only [eigenvalue]
    ring
  have hzeroSource : (0 : Lp ℝ 2 (surface.inducedAreaMeasure data))
      =ᵐ[surface.inducedAreaMeasure data] (0 : S → ℝ) :=
    Lp.coeFn_zero ℝ 2 (surface.inducedAreaMeasure data)
  obtain ⟨hsmooth, hclassical⟩ := H1.smooth_classical_of_continuous_drift_representative surface data
    (fun point => potential point - eigenvalue) hshiftPotential field hfield 0 0
    (0 : smoothFunctions S) hzeroSource value function hvalueRepresentative hzeroEquation
  refine ⟨eigenvalue, function, hsmooth, hpositive, ?_⟩
  intro point
  have hpoint := hclassical point
  rw [surfaceDriftOperator_sub_const] at hpoint
  change (surface.surfaceDriftOperator data potential field function point - eigenvalue * function point) +
    0 * function point = 0 at hpoint
  linarith

end

end JSPPenrose.SurfaceEnergy
