import JSPPenrose.TraceSlackSource

/-! Positive scalar curvature and ADM comparison with any strict residual trace margin. -/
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
    {r₁ r₂ rate ε η : ℝ}

theorem slack_deformation (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : ReflectiveSide J Ω) (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (ha : TraceBudget data a)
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
  let β : ℝ := 7/8
  have hβ : 3/4 < β := by norm_num [β]
  have pos : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  let makeBase (κ : ℝ) (hκ : 0 < κ) : ExhaustionData data :=
    ⟨c,b,r₁,r₂,rate,geom,β,pos,κ,hκ,4,le_rfl,1/8,⟨by norm_num,le_rfl⟩,
      1,one_pos,ε,hε,0,le_rfl,floorPenalty,floorPenalty_properties.1.continuous,
      floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
  obtain ⟨κ,hκ,source,C,hC,alln⟩ :=
    prepared_classical_double c b data J hj r₁ r₂ rate β geom pos hβ₁
      (traceReserve data a) (traceReserve_continuous data a) ha.positive
      (fun e h => traceReserve_end (makeBase 1 one_pos) a e h (hmend e h))
  let Q₀ := makeBase κ hκ.1
  obtain ⟨R,hR⟩ := large_unsigned_trace c b hε ha.1 hΩ hside he.excludes hw.excludes
  obtain ⟨n,hn,hlarge,hflux⟩ := ((eventually_ge_atTop (4:ℝ)).and
    ((eventually_ge_atTop R).and (Q₀.uniform_flux_lower hβ floorPenalty_properties.1 hC.le
      (show 0 < η*(8*Real.pi) by positivity)))).exists
  let Q := Q₀.withProfile hC.le hn
  obtain ⟨_lower,_hl,allτ⟩ := alln n ε hn hε
  have hg : ∃ G : Q.LocalLimit, G.symmetric J ∧ (∀ p, -ε < Q.height G.F G.Z p) := by
    obtain ⟨G,_,_,_,_,_,o,e,_,h',_⟩ :=
      allτ (Deformation.capillarity ε n) (Deformation.capillarity_pos _ _) (1/8) ⟨by norm_num,le_rfl⟩
    exact ⟨G,⟨hj,o,e⟩,h'⟩
  obtain ⟨G,hs,hg⟩ := hg
  have hbound := hR Q rfl rfl hlarge rfl rfl G hs.2.1 (fun p => (hg p).le)
  obtain ⟨L,h₁,h₂⟩ := G.finite_flux hs floorPenalty_properties.1 hrate
  have hlow := (hflux hn G J hs).2 L h₁
  have hL : -(L/(8*Real.pi)) ≤ η := by
    rw [← neg_div,div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
    linarith only [hlow]
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,G,hs,hg,fun e y hy => ⟨Q.physical_dominates e _ _ hy (hg _),
    G.positive_of_reserve floorPenalty_properties.1 hbound source e hy⟩,
    -(L/(8*Real.pi)),hL,?_⟩
  intro e hm
  have ht : Tendsto (G.outFlux e) atTop (𝓝 L) := by
    rcases Set.mem_insert_iff.mp hm with h|h
    · exact h.symm ▸ h₁
    exact (Set.mem_singleton_iff.mp h).symm ▸ h₂
  exact ⟨fun q hq hq₁ hq₂ => G.physical_first_order floorPenalty_properties.1
    (e:=e) hm hrate hq hq₁ hq₂,fun E hE => by
      rw [← sub_eq_add_neg]
      exact G.physical_energy floorPenalty_properties.1 hm hrate hE ht⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
