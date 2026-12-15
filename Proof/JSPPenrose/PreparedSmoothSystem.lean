import JSPPenrose.PreparedComparison
import JSPPenrose.ExhaustionSmoothMetric

/-! The smooth deformation on the entire prepared manifold with positive curvature, domination and controlled energies. -/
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

variable [T2Space N] {a : ℝ}
variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ}

theorem compared_smooth_deformation (hj : J.Exchanges c b)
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
        ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) G.F ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) G.Z ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) (Q.height G.F G.Z) ∧
        (∀ p, -ε < Q.height G.F G.Z p) ∧
        (∀ e : SmoothCoordinateChart M, ∀ y ∈ e.chart.target,
          ContDiffAt ℝ (⊤:ℕ∞) (Q.physical e G.F G.Z) y ∧
          (Q.physical e G.F G.Z y - Real.exp (-4*ε) • e.metricInCoordinates data y).PosDef ∧
          0 < coordinateScalarCurvature (Q.physical e G.F G.Z) y) ∧
        ∃ t : ℝ, t ≤ η ∧ ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)),
          (∀ q : ℝ, 0 < q → q < 1 → q < rate →
            TensorDecay 1 q (fun y => Q.physical e G.F G.Z y - 1)) ∧
          ∀ E : ℝ, Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E) →
            Tendsto (admEnergyFlux (Q.physical e G.F G.Z)) atTop (𝓝 (E+t)) := by
  obtain ⟨Q,hc,hb,heps,hr,hp,G,hs,hh,hg,hm⟩ :=
    compared_deformation hj geom hrate hmpos hmend hΩ hside ha he hw hε hη
  have hp' : ContDiff ℝ (⊤:ℕ∞) Q.penalty := hp.symm ▸ floorPenalty_properties.1
  obtain ⟨smoothF,smoothZ⟩ := G.smooth hp'
  exact ⟨Q,hc,hb,heps,hr,hp,G,hs,smoothF,smoothZ,G.smooth_height hp',hh,
    fun e y hy => ⟨G.smooth_physical hp' e hy,hg e y hy⟩,hm⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
