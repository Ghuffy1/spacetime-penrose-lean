import JSPPenrose.PreparedIntrinsicMetric
import JSPPenrose.PhysicalCurvatureIntegral
import JSPPenrose.PhysicalPairedEnergy
import JSPPenrose.PhysicalZeroConstraints

/-! Complete, time-symmetric, integrable positive-curvature deformations with a common finite energy on both ends. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

local instance PreparedCurvatureIntegralMeas : MeasurableSpace M := borel M
local instance PreparedCurvatureIntegralBorel : BorelSpace M := ⟨rfl⟩

variable [T2Space N] {a : ℝ}
variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ}

theorem prepared_integrable_metric (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    (hmpos : ∀ q, 0 < constraintMargin data q)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : ReflectiveSide J Ω) (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (ha : TraceAllowance data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    (hε : 0 < ε) (hη : 0 < η)
    {m : ℝ} (hm : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)) :
    ∃ D : SmoothInitialData M, IntrinsicComparison data D J c b rate ε η ∧
      Integrable D.scalarCurvature D.volume ∧ D.SatisfiesDominantEnergyCondition ∧
      D.HasIntegrableConstraints ∧ ∃ E ≤ m+η, ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)),
        Tendsto (admEnergyFlux (e.metricInCoordinates D)) atTop (𝓝 E) := by
  obtain ⟨Q,hc,hb,_,_,_,G,_,_,hp,h⟩ :=
    prepared_intrinsic_metric hj geom hrate hmpos hmend hΩ hside ha he hw hε hη
  let D := G.deformed hp
  obtain ⟨t,ht,hends⟩ := h.ends
  obtain ⟨I,_,hex⟩ := h.reflection
  have ha' : ∀ x : SpatialPoint, Q.baseRadius < ‖x‖ → x ∈ c.chart.target :=
    fun _ hx => Q.end_point c (by simp [hc]) hx.le
  have hm' := (hends c (by simp)).2 m hm
  have ht' (e : SmoothCoordinateChart M) (hu : e ∈ ({c,b}:Set (SmoothCoordinateChart M))) :
      Tendsto (admEnergyFlux (e.metricInCoordinates D)) atTop (𝓝 (m+t)) := by
    rcases hu with rfl|hu
    · exact hm'
    obtain rfl := mem_singleton_iff.mp hu
    exact paired_energy hex Q.baseRadius_pos ha' hm'
  obtain ⟨q,hq,hq'⟩ := exists_between (show 1/2 < min 1 rate from
    lt_min (by norm_num) hrate)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hq'
  have pos : ∀ p, 0 ≤ D.scalarCurvature p := fun p => (h.positive p).le
  have hi : Integrable D.scalarCurvature D.volume := by
    apply two_end_scalar_integral Q D pos hq
    rw [hc,hb]
    exact fun e hu => ⟨(hends e hu).1 q (by linarith only [hq]) h1 h2,_,ht' e hu⟩
  obtain ⟨dec,ic⟩ := time_symmetric_integrability h.zero geom.interior pos hi
  exact ⟨D,h,hi,dec,ic,m+t,add_le_add_right ht m,ht'⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
