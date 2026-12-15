import JSPPenrose.SurfaceLocalPrincipalData
import JSPPenrose.StabilityChartReconstruction
import JSPPenrose.ContinuousRepresentativeGluing
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
Every actual surface principal variational solution has a unique
continuous representative. The local bounds are fixed before the
solution and source, and transfer to this same global representative.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfacePrincipalRepresentativeInstance0 : MeasurableSpace M := borel M
local instance surfacePrincipalRepresentativeInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfacePrincipalRepresentativeInstance2 : MeasurableSpace S := borel S
local instance surfacePrincipalRepresentativeInstance3 : BorelSpace S := ⟨rfl⟩

def chartBall (center : S) (radius : ℝ) : Set S :=
  (extChartAt (𝓡 2) center).source ∩
    (extChartAt (𝓡 2) center) ⁻¹' ball ((extChartAt (𝓡 2) center) center) radius

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
theorem chartBall_isOpen (center : S) (radius : ℝ) : IsOpen (chartBall center radius) :=
  (continuousOn_extChartAt center).isOpen_inter_preimage (isOpen_extChartAt_source center) isOpen_ball

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
theorem mem_chartBall_self (center : S) {radius : ℝ} (hradius : 0 < radius) :
    center ∈ chartBall center radius := ⟨mem_extChartAt_source center, by exact (mem_ball_self (x:=(extChartAt (𝓡 2) center) center) hradius)⟩

omit [CompactSpace S] in
theorem coordinate_ae_to_chartBall (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (radius : ℝ) (representative : SurfacePoint → ℝ) (function : S → ℝ)
    (hequal : representative =ᵐ[volume.restrict
      (ball ((extChartAt (𝓡 2) center) center) radius)]
        function ∘ (extChartAt (𝓡 2) center).symm) :
    representative ∘ (extChartAt (𝓡 2) center)
      =ᵐ[(surface.inducedAreaMeasure data).restrict (chartBall center radius)] function := by
  let chart := extChartAt (𝓡 2) center
  let patch := chartBall center radius
  have hcoordinate : AEMeasurable chart ((surface.inducedAreaMeasure data).restrict chart.source) :=
    (continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet
  have habsolutely : surface.chartAreaMeasure data center ≪ (volume : Measure SurfacePoint) := by
    rw [surface.chartAreaMeasure_eq data center]
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  have hquasi : QuasiMeasurePreserving chart
      ((surface.inducedAreaMeasure data).restrict chart.source) (volume : Measure SurfacePoint) :=
    ⟨hcoordinate, habsolutely⟩
  have hquasiPatchBase : QuasiMeasurePreserving chart
      ((surface.inducedAreaMeasure data).restrict patch) (volume : Measure SurfacePoint) :=
    hquasi.mono_left (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set _ (show patch ⊆ chart.source from inter_subset_left)))
  have hrestricted := hquasiPatchBase.restrict
    (s := patch) (t := ball (chart center) radius) (fun _ hp => hp.2)
  change representative ∘ chart =ᵐ[(surface.inducedAreaMeasure data).restrict patch] function
  have hquasiPatch : QuasiMeasurePreserving chart
      ((surface.inducedAreaMeasure data).restrict patch) (volume.restrict (ball (chart center) radius)) := by
    simpa only [Measure.restrict_restrict_of_subset (subset_refl patch)] using hrestricted
  filter_upwards [hquasiPatch.ae_eq_comp hequal,
    ae_restrict_mem (chartBall_isOpen center radius).measurableSet] with point hpoint hpatch
  change representative (chart point) = function point
  change representative (chart point) = function (chart.symm (chart point)) at hpoint
  rwa [chart.left_inv hpatch.1] at hpoint

theorem H1.exists_continuous_principal_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : H1 surface data)
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hequation : ∀ test : H1 surface data, H1.dirichletForm surface data function test =
      inner ℝ source (H1.valueMap surface data test)) :
    ∃ representative : C(S, ℝ),
      (representative : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (H1.valueMap surface data function : S → ℝ) := by
  let : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact SurfacePoint S
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  have hlocal : ∀ point ∈ (univ : Set S), ∃ neighborhood : Set S, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ univ ∧ ∃ representative : S → ℝ,
        ContinuousOn representative neighborhood ∧
        representative =ᵐ[(surface.inducedAreaMeasure data).restrict neighborhood]
          (H1.valueMap surface data function : S → ℝ) := by
    intro center _
    obtain ⟨radius, hradius, constant, hconstant, holder, htarget, hdata⟩ :=
      H1.exists_local_principal_holder_data surface data center
    obtain ⟨representative, hae, hholder, hsup⟩ := hdata function source hequation
    refine ⟨chartBall center radius, chartBall_isOpen center radius,
      mem_chartBall_self center hradius, subset_univ _, representative ∘ (extChartAt (𝓡 2) center), ?_, ?_⟩
    · exact ((hholder.continuousOn (by norm_num)).mono ball_subset_closedBall).comp
        ((continuousOn_extChartAt center).mono inter_subset_left) (fun _ hp => hp.2)
    · exact coordinate_ae_to_chartBall surface data center radius representative _ hae
  obtain ⟨representative, hcontinuous, hae, _huniqueness⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      univ (H1.valueMap surface data function : S → ℝ) hlocal
  exact ⟨⟨representative, continuousOn_univ.mp hcontinuous⟩, by simpa only [Measure.restrict_univ] using! hae⟩

theorem H1.principal_representative_unique (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : H1 surface data)
    (first second : C(S, ℝ))
    (hfirst : (first : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] H1.valueMap surface data function)
    (hsecond : (second : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] H1.valueMap surface data function) :
    first = second := by
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  apply ContinuousMap.ext
  exact congrFun ((first.continuous.ae_eq_iff_eq (surface.inducedAreaMeasure data) second.continuous).mp
    (Filter.EventuallyEq.trans hfirst hsecond.symm))

theorem H1.principal_representative_local_bounds (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) :
    let base := (extChartAt (𝓡 2) center) center
    ∃ (radius : ℝ) (_ : 0 < radius) (constant : ℝ) (_ : 0 ≤ constant) (holder : ℝ≥0),
      closedBall base radius ⊆ (extChartAt (𝓡 2) center).target ∧
      ∀ (function : H1 surface data) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
        (representative : C(S, ℝ)),
        (∀ test : H1 surface data, H1.dirichletForm surface data function test =
          inner ℝ source (H1.valueMap surface data test)) →
        (representative : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] H1.valueMap surface data function →
        (∀ point ∈ chartBall center radius,
          ‖representative point‖ ≤ constant * (‖function‖ + ‖source‖)) ∧
        ∀ first ∈ chartBall center radius, ∀ second ∈ chartBall center radius,
          dist (representative first) (representative second) ≤
            (holder : ℝ) * (‖function‖ + ‖source‖) *
              dist ((extChartAt (𝓡 2) center) first) ((extChartAt (𝓡 2) center) second) ^ (1 / 2 : ℝ) := by
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  obtain ⟨radius, hradius, constant, hconstant, holder, htarget, hdata⟩ :=
    H1.exists_local_principal_holder_data surface data center
  refine ⟨radius, hradius, constant, hconstant, holder, htarget, ?_⟩
  intro function source representative hequation hrepresentative
  obtain ⟨localRepresentative, hae, hholder, hsup⟩ := hdata function source hequation
  have hlocalContinuous : ContinuousOn
      (localRepresentative ∘ (extChartAt (𝓡 2) center)) (chartBall center radius) :=
    ((hholder.continuousOn (by norm_num)).mono ball_subset_closedBall).comp
      ((continuousOn_extChartAt center).mono inter_subset_left) (fun _ hp => hp.2)
  have hlocalEqual : EqOn representative (localRepresentative ∘ (extChartAt (𝓡 2) center))
      (chartBall center radius) :=
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae hrepresentative)
        (coordinate_ae_to_chartBall surface data center radius localRepresentative _ hae).symm)
      (chartBall_isOpen center radius) representative.continuous.continuousOn hlocalContinuous
  refine ⟨?_, ?_⟩
  · intro point hpoint
    rw [hlocalEqual hpoint]
    exact hsup _ (ball_subset_closedBall hpoint.2)
  · intro first hfirst second hsecond
    rw [hlocalEqual hfirst, hlocalEqual hsecond]
    have h := hholder.dist_le (ball_subset_closedBall hfirst.2) (ball_subset_closedBall hsecond.2)
    simpa only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Lp.coe_nnNorm] using! h

end

end JSPPenrose.SurfaceEnergy
