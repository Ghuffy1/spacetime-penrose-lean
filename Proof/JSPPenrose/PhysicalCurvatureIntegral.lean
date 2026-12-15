import JSPPenrose.ExteriorCurvatureIntegral
import JSPPenrose.ExhaustionChartIntegrability
import JSPPenrose.ExhaustionFluxCutoff
import JSPPenrose.ContractionRegularity

/-! Transfer integrability of scalar curvature from Euclidean end coordinates to the intrinsic volume of the whole double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem

local instance PhysicalCurvatureIntegralMeas : MeasurableSpace M := borel M
local instance PhysicalCurvatureIntegralBorel : BorelSpace M := ⟨rfl⟩
variable {P}

open Exterior

theorem positive_end_integral (e : SmoothCoordinateChart M)
    (hint : ∀ p ∈ e.chart.source, (𝓡∂ 3).IsInteriorPoint p) {a q E : ℝ}
    (ha : 0 < a) (ht : ∀ x : SpatialPoint, a < ‖x‖ → x ∈ e.chart.target)
    (hq : 1/2 < q) (hd : TensorDecay 1 q (fun y => e.metricInCoordinates data y - 1))
    (he : Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E))
    (hp : ∀ p, 0 ≤ data.scalarCurvature p) :
    ∃ r : ℝ, IntegrableOn data.scalarCurvature (chartOuterTail e r) data.volume := by
  have h : FirstOrderEnd (e.metricInCoordinates data) q a :=
    ⟨hq,ha,hd,e.metricInCoordinates_symmetric data,
      fun x hx => e.metricInCoordinates_contDiffAt data (ht x hx),
      fun x hx => (e.metricInCoordinates_posDef data (ht x hx)).det_pos.ne'⟩
  let f := data.scalarCurvature ∘ e.chart.symm
  have hf : ContinuousOn f {x | a < ‖x‖} :=
    data.scalarCurvature_smooth.continuous.comp_continuousOn
      (e.chart.continuousOn_symm.mono (fun x hx => ht x hx))
  obtain ⟨R,hR,hi⟩ := h.scalar_integrable he hf (fun _ _ => hp _)
    (fun x hx => e.scalarCurvature_eq_coordinates data (ht x hx))
  obtain ⟨s,_,hs⟩ := h.density_bound
  let r := max s R
  let V := {x : SpatialPoint | r < ‖x‖}
  have vr : V ⊆ {x | R < ‖x‖} := fun x hx => show R < ‖x‖ from (le_max_right s R).trans_lt hx
  have va : V ⊆ {x | a < ‖x‖} := fun _ hx => hR.trans_lt (vr hx)
  have hv : V ⊆ e.chart.target := fun x hx => ht x (va hx)
  have ho : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hv' : chartOuterTail e r = e.chart.symm '' V := by
    ext p
    constructor
    · exact fun h => ⟨e.chart p,h.2,e.chart.left_inv h.1⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨e.chart.map_target (hv hy),?_⟩
    simpa only [V,mem_ofPred_eq,e.chart.right_inv (hv hy)] using hy
  refine ⟨r,?_⟩
  rw [hv',chart_integrability e data hint V ho hv _ (hf.mono va)]
  have hc := ((e.volumeDensity_continuousOn data).mono hv).mul (hf.mono va)
  apply ((hi.mono_set vr).norm.const_mul (2:ℝ)).mono'
    (hc.aestronglyMeasurable ho.measurableSet)
  apply ae_restrict_of_forall_mem ho.measurableSet
  intro x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hs x ((le_max_left s R).trans_lt hx)) (norm_nonneg _)

theorem two_end_scalar_integral (P : ExhaustionData data) (D : SmoothInitialData M)
    (hp : ∀ p, 0 ≤ D.scalarCurvature p) {q : ℝ} (hq : 1/2 < q)
    (h : ∀ e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)),
      TensorDecay 1 q (fun y => e.metricInCoordinates D y - 1) ∧
        ∃ E, Tendsto (admEnergyFlux (e.metricInCoordinates D)) atTop (𝓝 E)) :
    Integrable D.scalarCurvature D.volume := by
  have tail (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
      ∃ r : ℝ, IntegrableOn D.scalarCurvature (chartOuterTail e r) D.volume := by
    obtain ⟨hd,E,hE⟩ := h e he
    exact positive_end_integral e (fun p _ => P.geom.interior p) P.baseRadius_pos
      (fun _ hx => P.end_point e he hx.le) hq hd hE hp
  obtain ⟨r,hr⟩ := tail P.c (by simp)
  obtain ⟨s,hs⟩ := tail P.b (by simp)
  let V := chartOuterTail P.c r ∪ chartOuterTail P.b s
  have hc : IsCompact Vᶜ := isCompact_twoEndTruncation_of_one_cut P.c P.b P.geom.initial
    P.geom.first_exterior P.geom.second_exterior
  have hi : IntegrableOn D.scalarCurvature V D.volume := hr.union hs
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hall := hi.union (D.scalarCurvature_smooth.continuous.continuousOn.integrableOn_compact hc)
  rwa [union_compl_self,integrableOn_univ] at hall

end JSPPenrose.FixedProfileJet.ExhaustionData
