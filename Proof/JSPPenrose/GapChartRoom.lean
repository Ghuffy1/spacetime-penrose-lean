import JSPPenrose.GapChartContact

/-! A local transfer of the expansion inequality gives a uniform neighborhood inside every enclosing front. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


theorem room (h : Transfers data c s l k a R)
    (ha : 0 < R) (hc : closedBall a (2*R) ⊆ onChart c Z)
    (hd : IsClosed D) (hb : ExpansionBound data s l D) :
    ∃ d > (0:ℝ), ∀ E, IsClosed E → D ⊆ interior E → LowerFaceTest data s k E Z →
      Within (core c a R D) (weight a R) d (onChart c (interior E)) := by
  obtain ⟨δ,hδ,ht⟩ := h
  let d := min δ (R/R^4)
  have hd' : 0 < d := lt_min hδ (by positivity)
  have h₀ : d * R^4 ≤ R := (le_div_iff₀ (by positivity : 0<R^4)).mp (min_le_right _ _)
  have hc' : closedBall a R ⊆ c.chart.target :=
    (closedBall_subset_closedBall (by linarith : R ≤ 2 * R)).trans
      (hc.trans inter_subset_left)
  have hk : Within (core c a R D) (weight a R) d (closedBall a (2*R)) :=
    weight_room inter_subset_left h₀ hd'.le
  refine ⟨d,hd',?_⟩
  intro E he hi hf
  by_contra hn
  obtain ⟨t,ht',x,hx,y,hy,heq,hp,hw⟩ :=
    first_touch (core_compact hc' hd) (onChart_open c isOpen_interior)
      (fun _ hz => ⟨hc' hz.1,hi hz.2⟩) weight_continuous (fun z _ => weight_nonneg a R z)
      hd' (isCompact_closedBall _ _) hk hn
  have hx' := inside_of_weight hx.1 hp
  have hs := hc (hk x hx (mem_closedBall.mpr
    (heq.trans_le (mul_le_mul_of_nonneg_right ht'.2 hp.le))))
  have hu : c.chart.symm y ∈ E := closure_onChart he hs.1 hy.1
  have hfr : c.chart.symm y ∈ frontier E := by
    refine ⟨subset_closure hu,fun hz => hy.2 ?_⟩
    exact (onChart_open _ isOpen_interior).interior_eq.symm.subset ⟨hs.1,hz⟩
  obtain ⟨φ,hφ,hg,hz,hq,hk'⟩ := hf c y hs.1 hfr hs.2
  obtain ⟨F,hF,hs',hW,hr,hg',hu'⟩ := ht t ⟨ht'.1,ht'.2.trans (min_le_left _ _)⟩
    x hx' y heq φ hφ hg hk'
  exact hu'.not_ge (pull_contact hc' hb he hx hx' hw hs.1 hz hq hF hs' hW hr hg')

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
