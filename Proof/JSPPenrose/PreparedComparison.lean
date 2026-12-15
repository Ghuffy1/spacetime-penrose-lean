import JSPPenrose.PreparedPositiveMass

/-! Existence of a symmetric deformation with positive scalar curvature and an upper energy error from the two signed comparisons. -/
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

structure SeparatedSign (data : SmoothInitialData M) (Ω : Set M)
    (base : SmoothInitialData N) (s a : ℝ) where
  H : Set N
  F : Set N
  k : ℝ
  b : ℝ
  lower : -a ≤ k
  upper : k ≤ b
  collar : CollarComparison data Ω base H F s k b
  separated : Disjoint F (supportRegion base s b H)

variable [T2Space N] {a : ℝ}

theorem SeparatedSign.excludes (h : SeparatedSign data Ω base s a) :
    ¬ NegativeSupportSet data s (-a) Ω :=
  fun he => h.collar.excludes h.upper h.separated (he.mono_level h.lower)

variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ}

theorem compared_deformation (hj : J.Exchanges c b)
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
        (∀ p, -ε < Q.height G.F G.Z p) ∧
        (∀ e : SmoothCoordinateChart M, ∀ y ∈ e.chart.target,
          (Q.physical e G.F G.Z y - Real.exp (-4*ε) • e.metricInCoordinates data y).PosDef ∧
          0 < coordinateScalarCurvature (Q.physical e G.F G.Z) y) ∧
        ∃ t : ℝ, t ≤ η ∧ ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)),
          (∀ q : ℝ, 0 < q → q < 1 → q < rate →
            TensorDecay 1 q (fun y => Q.physical e G.F G.Z y - 1)) ∧
          ∀ E : ℝ, Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E) →
            Tendsto (admEnergyFlux (Q.physical e G.F G.Z)) atTop (𝓝 (E+t)) := by
  obtain ⟨κ,hκ,_,C,hC,H⟩ := prepared_positive_mass c b data J hj r₁ r₂ rate (7/8) geom
    hrate (by norm_num) (by norm_num) hmpos hmend Ω hΩ hside a ha he.excludes hw.excludes
  obtain ⟨n,hn,h⟩ := (H ε hε (1/8) ⟨by norm_num,le_rfl⟩ η hη).exists
  obtain ⟨l,hl,G,hG,hs,_,_,hc,L,hL,hh⟩ := h
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,G,hs,fun p => hl.1.trans_le (hG.2.2.1 p),?_,
    -(L/(8*Real.pi)),by linarith only [hL],?_⟩
  · exact fun e y hy => ⟨(hG.2.2.2.2.2 e y hy).2.2.1,hc e y hy⟩
  · intro e hm
    exact ⟨(hh e hm).1,fun E hv => (hh e hm).2.2 E hv |>.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
