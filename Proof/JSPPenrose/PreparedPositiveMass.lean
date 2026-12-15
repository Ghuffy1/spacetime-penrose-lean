import JSPPenrose.PhysicalTraceAllowance

/-! Positive scalar curvature and the common mass estimate after signed support exclusion on a prepared double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]


open ExhaustionData

theorem prepared_positive_mass [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (J : SheetReflection data) (hj : J.Exchanges c b)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate)
    (hrate : 1/2 < rate) (hβ : 3/4 < β) (hβ₁ : β<1)
    (hmpos : ∀ q, 0<constraintMargin data q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤constraintMargin data (e.chart.symm y))
    (Ω : Set M) (hΩ : ReflectiveSide J Ω)
    (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (a : ℝ) (ha : TraceAllowance data a)
    (he : ¬ NegativeSupportSet data 1 (-a) Ω)
    (hw : ¬ NegativeSupportSet data (-1) (-a) Ω) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ : ℝ, ∃ hκ : κ ∈ Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤constraintMargin data q/4) ∧ ∃ C : ℝ, ∃ hC : 0 < C,
      ∀ ε : ℝ, ∀ hε : 0<ε, ∀ δ : ℝ, ∀ hδ : δ ∈ Ioc (0:ℝ) (1/8),
      ∀ η > (0:ℝ), ∀ᶠ n : ℝ in atTop, ∃ hn : 4 ≤ n,
      let τ := Deformation.capillarity ε n
      let P : ExhaustionData data :=
        ⟨c,b,r₁,r₂,rate,geom,β,by linarith only [hβ],κ,hκ.1,n,hn,δ,hδ,τ,
          Deformation.capillarity_pos _ _,ε,hε,C*(1+n)^2,mul_nonneg hC.le (sq_nonneg _),
          floorPenalty,floorPenalty_properties.1.continuous,
          floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
      ∃ lower∈Ioo (-ε) 0, ∃ G : P.LocalLimit,
        ControlledDeformation G J lower ∧ G.symmetric J ∧
        (∀ p, |P.τ * G.F p| < a) ∧
        (∀ p, G.traceCost p ≤ constraintMargin data p/4) ∧
        (∀ e : SmoothCoordinateChart M, ∀ y ∈ e.chart.target,
          0 < coordinateScalarCurvature (P.physical e G.F G.Z) y) ∧
        ∃ L : ℝ, -η ≤ L/(8*Real.pi) ∧
          ∀ e∈({c,b}:Set (SmoothCoordinateChart M)),
            (∀ q : ℝ, 0 < q → q < 1 → q < rate →
              TensorDecay 1 q (fun y => P.physical e G.F G.Z y - 1)) ∧
            Tendsto (G.outFlux e) atTop (𝓝 L) ∧
            ∀ E : ℝ, Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E) →
              E - L/(8*Real.pi) ≤ E + η ∧
              Tendsto (admEnergyFlux (P.physical e G.F G.Z)) atTop (𝓝 (E-L/(8*Real.pi))) := by

  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_mass c b data J hj r₁ r₂ rate β geom
    hrate hβ hβ₁ hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro ε hε δ hδ η hη
  obtain ⟨N,hN⟩ := large_unsigned_trace c b hε ha.1 hΩ hside he hw
  filter_upwards [alln ε hε δ hδ η hη,eventually_ge_atTop N] with n hn hlarge
  obtain ⟨hn,h⟩ := hn
  refine ⟨hn,?_⟩
  intro τ P
  obtain ⟨lower,hl,G,ok,hs,rest⟩ := h
  have hbound : ∀ p, |P.τ * G.F p| < a :=
    hN P rfl rfl hlarge rfl rfl G ok.1 (fun p => hl.1.le.trans (ok.2.2.1 p))
  exact ⟨lower,hl,G,ok,hs,hbound,G.cost_of_allowance ha hbound,
    fun e _ hy => G.positive_curvature ok ha hbound e hy,rest⟩

end JSPPenrose.FixedProfileJet
