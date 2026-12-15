import JSPPenrose.PreparedSmoothSystem
import JSPPenrose.PhysicalBackgroundComplete
import JSPPenrose.PhysicalIntrinsicEnds
import JSPPenrose.PhysicalIntrinsicSymmetry

/-! Smooth complete intrinsic positive-scalar-curvature metrics on the prepared double, with controlled energies and area distortion. -/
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

structure IntrinsicComparison [T2Space M] (source target : SmoothInitialData M)
    (J : SheetReflection source) (c b : SmoothCoordinateChart M) (rate ε η : ℝ) : Prop where
  complete : target.IsComplete
  positive : ∀ p, 0 < target.scalarCurvature p
  zero : ∀ p, target.secondFundamentalForm p = 0
  reflection : ∃ I : SheetReflection target, I.map = J.map ∧ I.Exchanges c b
  distance : ∀ p q, source.riemannianEDist p q ≤
    ENNReal.ofReal (Real.exp (2*ε)) * target.riemannianEDist p q
  area : ∀ S : SmoothClosedSurface M, Real.exp (-4*ε) * S.realArea source ≤ S.realArea target
  ends : ∃ t : ℝ, t ≤ η ∧ ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)),
    (∀ q : ℝ, 0 < q → q < 1 → q < rate →
      TensorDecay 1 q (fun y => e.metricInCoordinates target y - 1)) ∧
    ∀ E : ℝ, Tendsto (admEnergyFlux (e.metricInCoordinates source)) atTop (𝓝 E) →
      Tendsto (admEnergyFlux (e.metricInCoordinates target)) atTop (𝓝 (E+t))

variable [T2Space N] {a : ℝ}
variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ}

theorem prepared_intrinsic_metric (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    (hmpos : ∀ q, 0 < constraintMargin data q)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : ReflectiveSide J Ω) (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (ha : TraceAllowance data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ Q : ExhaustionData data, Q.c = c ∧ Q.b = b ∧ Q.ε = ε ∧ Q.rate = rate ∧
      Q.penalty = floorPenalty ∧ ∃ G : Q.LocalLimit, G.symmetric J ∧
        (∀ p, -ε < Q.height G.F G.Z p) ∧ ∃ hp : ContDiff ℝ (⊤:ℕ∞) Q.penalty,
          IntrinsicComparison data (G.deformed hp) J c b rate ε η := by
  obtain ⟨Q,hc,hb,heps,hr,hp,G,hs,_,_,_,hh,hg,t,ht,hm⟩ :=
    compared_smooth_deformation hj geom hrate hmpos hmend hΩ hside ha he hw hε hη
  have hp' : ContDiff ℝ (⊤:ℕ∞) Q.penalty := hp.symm ▸ floorPenalty_properties.1
  refine ⟨Q,hc,hb,heps,hr,hp,G,hs,hh,hp',G.deformed_complete hp' hh Q.background_complete,
    G.intrinsic_positive hp' (fun e y hy => (hg e y hy).2.2),G.deformed_zero hp',
    ⟨G.deformedReflection hp' hs,rfl,?_⟩,G.deformed_distance hp' hh,G.deformed_area hp' hh,
    t,ht,?_⟩
  · rw [← hc,← hb]
    exact G.deformed_exchange hp' hs
  intro e he'
  have hu : e ∈ ({Q.c,Q.b}:Set (SmoothCoordinateChart M)) := by rwa [hc,hb]
  exact ⟨fun q hq h1 h2 => G.deformed_decay hp' hu ((hm e he').1 q hq h1 h2),
    fun E hE => ((hm e he').2 E hE).congr' (G.deformed_flux hp' hu).symm⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
