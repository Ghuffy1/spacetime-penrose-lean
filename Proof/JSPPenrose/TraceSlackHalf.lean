import JSPPenrose.TraceSlackDeformation
import JSPPenrose.PreparedMinimalHalf

/-! The full trace cost is compatible with the smooth metric comparison, integrable scalar curvature, second-order decay and minimal fixed surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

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


variable {a : ℝ} {P : ExhaustionData data}
open AsymptoticEnd Bornology RestCorrection
set_option maxHeartbeats 700000

variable [T2Space N]
variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ} {S : ClosedSurface M}

theorem slack_intrinsic_metric (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : ReflectiveSide J Ω) (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (ha : TraceBudget data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ Q : ExhaustionData data, Q.c = c ∧ Q.b = b ∧ Q.ε = ε ∧ Q.rate = rate ∧
      Q.penalty = floorPenalty ∧ ∃ G : Q.LocalLimit, G.symmetric J ∧
        (∀ p, -ε < Q.height G.F G.Z p) ∧ ∃ hp : ContDiff ℝ (⊤:ℕ∞) Q.penalty,
          IntrinsicComparison data (G.deformed hp) J c b rate ε η := by
  obtain ⟨Q,hc,hb,heps,hr,hp,G,hs,hh,hg,t,ht,hm⟩ :=
    slack_deformation hj geom hrate hmend hΩ hside ha he hw hε hη
  have hp' : ContDiff ℝ (⊤:ℕ∞) Q.penalty := hp.symm ▸ floorPenalty_properties.1
  refine ⟨Q,hc,hb,heps,hr,hp,G,hs,hh,hp',G.deformed_complete hp' hh Q.background_complete,
    G.intrinsic_positive hp' (fun e y hy => (hg e y hy).2),G.deformed_zero hp',
    ⟨G.deformedReflection hp' hs,rfl,?_⟩,G.deformed_distance hp' hh,G.deformed_area hp' hh,
    t,ht,?_⟩
  · rw [← hc,← hb]
    exact G.deformed_exchange hp' hs
  intro e he'
  have hu : e ∈ ({Q.c,Q.b}:Set (SmoothCoordinateChart M)) := by rwa [hc,hb]
  exact ⟨fun q hq h1 h2 => G.deformed_decay hp' hu ((hm e he').1 q hq h1 h2),
    fun E hE => ((hm e he').2 E hE).congr' (G.deformed_flux hp' hu).symm⟩

theorem slack_minimal_half (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => c.metricInCoordinates data x - 1))
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : SmoothHalf J Ω S c)
    (ha : TraceBudget data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    (hε : 0 < ε) (hη : 0 < η)
    {m : ℝ} (hm : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)) :
    ∃ D : SmoothInitialData M, IntrinsicComparison data D J c b rate ε η ∧
      ∃ E ≤ m+η, MinimalHalf D Ω S c b E := by
  obtain ⟨Q,hc,hb,_,hr,_,G,_,_,hp,h⟩ :=
    slack_intrinsic_metric hj geom hrate hmend hΩ.toReflectiveSide hΩ.side ha he hw hε hη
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
  refine ⟨D,h,m+t,add_le_add_right ht m,h.minimal_half geom hΩ hi hq ?_⟩
  intro e hu
  have hu' : e ∈ ({Q.c,Q.b}:Set (SmoothCoordinateChart M)) := by rwa [hc,hb]
  have hg' : TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1) := by
    rcases hu with rfl|hu
    · exact hg
    obtain rfl := mem_singleton_iff.mp hu
    apply tensorDecay_of_coordinate_tail_eq (radius:=Q.baseRadius) _ hg
    exact fun x hx => congrArg (fun A => A - 1) (paired_end_metric hj (ha' x hx))
  exact ⟨G.deformed_second_order hp hu' (by rwa [hr]) hs hg' (by linarith only [hq]) h1
    (by rwa [hr]),ht' e hu⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
