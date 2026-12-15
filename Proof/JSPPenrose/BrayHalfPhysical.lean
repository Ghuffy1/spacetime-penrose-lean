import JSPPenrose.BrayHalfNormalized
import JSPPenrose.BrayHalfDeform

/-! Transfer of the compact barrier under changes of scale and local changes of the metric. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfPhysicalMeas : MeasurableSpace M := borel M
local instance BrayHalfPhysicalBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {G : SmoothInitialData M} {K : Set M} {s k a d : ℝ}
  {S : ClosedSurface M} {J : SheetReflection D}

theorem enclosed_minimal [SigmaCompactSpace M]
    (hk : IsClosed K) (hs : frontier Ω ⊆ K)
    (hc : ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ K →
      Controlled D Ω (fun _ => 1) w) :
    enclosed D Ω ⊆ K := by
  rintro x (h|⟨hx,hx'⟩)
  · exact hs h
  by_contra hn
  have hi : x ∈ interior Ω := by by_contra ha; exact hn (hs ⟨hx',ha⟩)
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hxL,hl⟩ := exists_compact_subset (isOpen_interior.sdiff hk)
    (show x ∈ interior Ω \ K from ⟨hi,hn⟩)
  obtain ⟨ρ,hρ,hb,hsub,he⟩ := bump hL hxL
  have hc' := hc ρ hρ.continuous (hL.of_isClosed_subset (isClosed_tsupport ρ) hsub)
    ((hsub.trans hl).trans (sdiff_subset_sdiff_left interior_subset))
  exact not_le_of_gt (show 0 < ρ x by rw [he.eq_of_nhds]; norm_num)
    (hx ρ hc' (fun y => (hb y).1))

omit [T2Space M] in
theorem change_metric (h : ExpansionBound D s k K)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hz' : ∀ x, G.secondFundamentalForm x = 0)
    (he : ∀ b : SmoothCoordinateChart M, ∀ y ∈ b.chart.target, b.chart.symm y ∈ K →
      b.metricInCoordinates D =ᶠ[𝓝 y] b.metricInCoordinates G) :
    ExpansionBound G s k K := by
  intro b y hy hp φ hφ hv h0 hs
  have ht : chartExpansion D b s φ y = chartExpansion G b s φ y :=
    test_germ (he b y hy hp)
      ((symmetric_coordinates hz _ _).trans (symmetric_coordinates hz' _ _).symm)
      EventuallyEq.rfl s
  rw [← ht]
  exact h b y hy hp φ hφ hv h0 hs

theorem Source.zero (h : Source D Ω c q a F) (ha : 0 < a)
    (hz : ∀ x, D.secondFundamentalForm x = 0) (x : M) :
    (h.physical ha).secondFundamentalForm x = 0 :=
  conformal_zero hz _ _ x

theorem Source.compact [SigmaCompactSpace M]
    (h : Source D Ω c q a F) (ha : 0 < a) (he : EndOfHalf Ω c)
    (ho : IsOpen Ω) (hne : ∃ f, Transition Ω f)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    IsCompact (enclosed (h.physical ha) Ω) := by
  have hz' : ∀ x, (h.normalized ha).secondFundamentalForm x = 0 :=
    conformal_zero (h.zero ha hz) _ _
  have hk := enclosed_compact he ho hi hz' hq (h.normalized_decay ha he hq hg)
  refine hk.of_isClosed_subset (enclosed_closed _ _)
    (enclosed_minimal (enclosed_closed _ _) subset_union_left ?_)
  intro w hw hK hs
  exact (controlled_conformal (h.physical ha) (U:=fun _ => a⁻¹) contMDiff_const
    (fun _ => inv_pos.mpr ha) hi hw hK hs).scale_metric hne ha
    (fun _ => (mul_inv_cancel₀ ha.ne').symm)

theorem Source.seam (h : Source D Ω c q a F) (ha : 0 < a)
    (hΩ : SmoothHalf J Ω S c) (hz : ∀ x, D.secondFundamentalForm x = 0) (s : ℝ) :
    ExpansionBound (h.physical ha) s 0 (frontier Ω) := by
  apply change_metric (seam_expansion hΩ hz s) hz (h.zero ha hz)
  intro b y hy hx
  have hn : b.chart.symm y ∉ tsupport F := fun ht => hx.2
    (hΩ.isOpen.interior_eq.ge (h.inside ht))
  filter_upwards [(b.chart.continuousAt_symm hy).tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hn)] with z hz
  change b.metricInCoordinates D z = factor F (b.chart.symm z)^4 • b.metricInCoordinates D z
  simp [factor,hz]

theorem Source.expansion [SigmaCompactSpace M]
    (h : Source D Ω c q a F) (ha : 0 < a)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hΩ : SmoothHalf J Ω S c)
    (hz : ∀ x, D.secondFundamentalForm x = 0) (s : ℝ) :
    ExpansionBound (h.physical ha) s 0 (enclosed (h.physical ha) Ω) := by
  apply expansion_of_frontier
  intro x hx _
  by_cases hfr : x ∈ frontier Ω
  · exact ((h.seam ha hΩ hz s).point hfr).enlarge (Eventually.of_forall fun _ ht => Or.inl ht)
  obtain ⟨hs,hc⟩ := hx.resolve_left hfr
  have ho : Ω ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (by by_contra hn; exact hfr ⟨hc,hn⟩)
  exact (residual_bound hi (h.zero ha hz) s ho hs).enlarge
    ((eventually_mem_set.mpr ho).mono fun _ hy h' => Or.inr ⟨h',subset_closure hy⟩)

theorem Source.transport (h : Source D Ω c q a F) (ha : 0 < a)
    (h' : Source D Ω c q (a-d) (advance F d f)) (ha' : 0 < a-d)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hK : ExpansionBound (h.physical ha) s k K)
    (hs : Disjoint (tsupport f) K) :
    ExpansionBound (h'.physical ha') s k K := by
  apply change_metric hK (h.zero ha hz) (h'.zero ha' hz)
  intro b y hy hx
  have hn : b.chart.symm y ∉ tsupport f := fun ht => Set.disjoint_left.mp hs ht hx
  filter_upwards [(b.chart.continuousAt_symm hy).tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hn)] with z hz
  change factor F (b.chart.symm z)^4 • b.metricInCoordinates D z =
    factor (advance F d f) (b.chart.symm z)^4 • b.metricInCoordinates D z
  simp [factor,advance,hz]

theorem Source.away [SigmaCompactSpace M] (h : Source D Ω c q a F) (ha : 0 < a)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hs : tsupport f ⊆ Ω \ enclosed (h.physical ha) Ω) :
    Away D Ω (factor F) f :=
  away_of_control hs (fun _ hw hk hsub =>
    controlled_conformal D h.factor_smooth (h.factor_positive ha) hi hw hk hsub)

end Diffuse

end JSPPenrose.BrayHalf

