import JSPPenrose.SurfacePrincipalC0
import JSPPenrose.SurfacePositiveResolvent

/-!
The actual large-shift surface drift resolvent lifts to a compact,
order-preserving operator on the continuous functions on the surface.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftC0Instance0 : MeasurableSpace M := borel M
local instance surfaceDriftC0Instance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftC0Instance2 : MeasurableSpace S := borel S
local instance surfaceDriftC0Instance3 : BorelSpace S := ⟨rfl⟩

local instance surfaceDriftC0Finite (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    IsFiniteMeasure (surface.inducedAreaMeasure data) :=
  ⟨surface.inducedAreaMeasure_univ_lt_top data⟩

def H1.principalSourceMap (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) (shift : ℝ)
    (resolvent : Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] H1 surface data) :
    Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  ContinuousLinearMap.id ℝ _ - (2:ℝ) • ((H1.directionalMap surface data field hfield).comp resolvent) -
    ((coefficientMap surface data (driftZerothCoefficient surface data potential field)
      (driftZerothCoefficient_continuous surface data potential hpotential field hfield)).comp
        ((H1.valueMap surface data).comp resolvent)) -
    shift • ((H1.valueMap surface data).comp resolvent)

omit [CompactSpace S] in
theorem continuous_nonneg_of_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : C(S, ℝ))
    (hnonnegative : ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ function point) :
    ∀ point, 0 ≤ function point := by
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  have hclosed : IsClosed {point : S | 0 ≤ function point} :=
    isClosed_le continuous_const function.continuous
  have hae : {point : S | 0 ≤ function point} =ᵐ[surface.inducedAreaMeasure data] univ := by
    filter_upwards [hnonnegative] with point hpoint
    simp only [mem_univ, iff_true]
    exact hpoint
  have hequal := hclosed.ae_eq_univ_iff_eq.mp hae
  intro point
  have hmem : point ∈ ({point : S | 0 ≤ function point} : Set S) := by rw [hequal]; trivial
  exact hmem

theorem H1.exists_positive_compact_continuous_drift_resolvent
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold,
      ∃ (resolvent : Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] H1 surface data)
        (continuousResolvent : C(S, ℝ) →L[ℝ] C(S, ℝ)),
        IsCompactOperator resolvent ∧ IsCompactOperator continuousResolvent ∧
        (∀ source test, H1.shiftedDriftForm surface data potential hpotential field hfield shift
          (resolvent source) test = inner ℝ source (H1.valueMap surface data test)) ∧
        (∀ source value, (∀ test,
          H1.shiftedDriftForm surface data potential hpotential field hfield shift value test =
            inner ℝ source (H1.valueMap surface data test)) → value = resolvent source) ∧
        (∀ source : C(S, ℝ),
          (continuousResolvent source : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
            H1.valueMap surface data (resolvent
              (ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ source))) ∧
        (∀ source : C(S, ℝ), (∀ point, 0 ≤ source point) →
          ∀ point, 0 ≤ continuousResolvent source point) ∧
        (∀ first second : C(S, ℝ), (∀ point, first point ≤ second point) →
          ∀ point, continuousResolvent first point ≤ continuousResolvent second point) := by
  let : IsFiniteMeasure (surface.inducedAreaMeasure data) :=
    ⟨surface.inducedAreaMeasure_univ_lt_top data⟩
  obtain ⟨threshold, hthreshold⟩ := H1.exists_positive_compact_drift_resolvent surface data
    potential hpotential field hfield
  refine ⟨threshold, fun shift hshift => ?_⟩
  obtain ⟨resolvent, hcompact, _hcompactL2, hequation, hunique, hpositive, hordered⟩ :=
    hthreshold shift hshift
  let inclusion := ContinuousMap.toLp (E := ℝ) 2 (surface.inducedAreaMeasure data) ℝ
  let solution := resolvent.comp inclusion
  let sourceMap := (H1.principalSourceMap surface data potential hpotential field hfield shift resolvent).comp
    inclusion
  have hprincipal (source : C(S, ℝ)) (test : H1 surface data) :
      H1.dirichletForm surface data (solution source) test =
        inner ℝ (sourceMap source) (H1.valueMap surface data test) :=
    H1.principal_equation_of_shifted_drift surface data potential hpotential field hfield shift
      (inclusion source) (solution source) (hequation (inclusion source)) test
  obtain ⟨continuousResolvent, hcompactContinuous, hrepresentative⟩ :=
    H1.exists_compact_continuous_principal_lift surface data solution sourceMap hprincipal
  refine ⟨resolvent, continuousResolvent, hcompact, hcompactContinuous, hequation, hunique,
    hrepresentative, ?_, ?_⟩
  · intro source hsource
    have hsourceAE : ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ inclusion source point := by
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) source]
        with point hpoint
      rw [hpoint]
      exact hsource point
    apply continuous_nonneg_of_ae surface data (continuousResolvent source)
    filter_upwards [hrepresentative source, hpositive (inclusion source) hsourceAE]
      with point hvalue hnonnegative
    rw [hvalue]
    exact hnonnegative
  · intro first second hsource point
    have hsourceAE : ∀ᵐ point ∂surface.inducedAreaMeasure data,
        inclusion first point ≤ inclusion second point := by
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) first,
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) second] with other hfirst hsecond
      rw [hfirst, hsecond]
      exact hsource other
    have hnonnegative : ∀ other, 0 ≤ (continuousResolvent second - continuousResolvent first) other := by
      apply continuous_nonneg_of_ae surface data (continuousResolvent second - continuousResolvent first)
      filter_upwards [hrepresentative first, hrepresentative second,
        hordered (inclusion first) (inclusion second) hsourceAE] with other hfirst hsecond horder
      change 0 ≤ continuousResolvent second other - continuousResolvent first other
      rw [hfirst, hsecond]
      exact sub_nonneg.mpr horder
    exact sub_nonneg.mp (hnonnegative point)

end

end JSPPenrose.SurfaceEnergy
