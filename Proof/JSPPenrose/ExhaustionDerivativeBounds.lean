import JSPPenrose.ExhaustionFirstBounds

/-! Interior estimates on a fixed smaller region yield derivative bounds independent of every later cut radius. -/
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

theorem trace_pair_on (u : P.Solution) {D : Set M} (hd : D ⊆ P.cut u.r)
    {B C : ℝ} (high : ∀ q ∈ P.cut u.r, u.Z q ≤ B)
    (cap : ∀ q ∈ P.cut u.r, |P.τ*u.F q| ≤ C) :
    C1InteriorTracePair D data P.n (-P.ε) B C P.δ P.τ P.ε P.size P.positive
      P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty u.F u.Z 1 0 := by
  have subset : interior D ∩ (𝓡∂ 3).interior M ⊆ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M :=
    inter_subset_inter_left _ (interior_mono hd)
  have U : interior D ∩ (𝓡∂ 3).interior M ⊆ P.cut u.r :=
    subset.trans (inter_subset_left.trans interior_subset)
  refine ⟨fun x hx => u.equations.first_regular.contMDiffAt
      (mem_interior_iff_mem_nhds.mp (subset hx).1),
    fun x hx => u.equations.second_regular.contMDiffAt
      (mem_interior_iff_mem_nhds.mp (subset hx).1),
    le_of_eq abs_one,⟨le_rfl,by norm_num⟩,
    fun e y hy hm => P.first_trace u e y hy (subset hm),?_,?_,
    fun x hx => high x (U hx),fun x hx => cap x (U hx)⟩
  · intro e he V ho ht hv
    exact u.equations.interior_equation e he V ho ht (fun y hy => subset (hv y hy))
  intro x hx
  exact (u.floor x (U hx)).trans_eq (truncationHeight_eq_interior data (P.cut u.r) u.F u.Z
    P.n P.positive (subset hx).1)

theorem uniform_second_on_compact {K : Set M} (hk : IsCompact K) :
    ∃ C ≥ (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ K,
      data.tangentNorm x (data.gradient u.Z x) ≤ C := by
  obtain ⟨r,hr⟩ := (P.covers_compact hk).exists
  obtain ⟨B,_,a,high⟩ := P.ceiling
  obtain ⟨D,_,cap⟩ := P.cap_bound
  obtain ⟨hρ,h₀,h₁,_⟩ := P.weights
  let L := max r a
  obtain ⟨C,hC,bd⟩ := compact_C1_tensor_gradient (P.cut r) data P.n
    (-P.ε) B D P.δ P.τ P.ε P.size P.positive P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty
    hρ h₀ h₁ P.pen hk (fun x hx => ⟨hr hx,P.geom.interior x⟩)
  refine ⟨C,hC,L,?_⟩
  intro u hu
  specialize bd 0 u.F u.Z 1 0
  rw [physical_parameter] at bd
  exact bd (P.trace_pair_on u (P.cuts_grow ((le_max_left _ _).trans hu))
    (high u ((le_max_right _ _).trans hu)) (cap u))

theorem uniform_on_compact {K : Set M} (hk : IsCompact K) :
    ∃ C > (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r →
      K ⊆ interior (P.cut u.r) ∧ ∀ x ∈ K,
        |u.F x| ≤ C ∧ |u.Z x| ≤ C ∧ data.tangentNorm x (data.gradient u.F x) ≤ C ∧
        data.tangentNorm x (data.gradient u.Z x) ≤ C := by
  obtain ⟨r,hr⟩ := (P.covers_compact hk).exists
  obtain ⟨B,hB,a,h₁⟩ := P.global_bounds
  obtain ⟨D,_,b,h₂⟩ := P.uniform_second_on_compact hk
  refine ⟨max B D,hB.trans_le (le_max_left _ _),max r (max a b),?_⟩
  intro u hu
  have hit : K ⊆ interior (P.cut u.r) :=
    hr.trans (interior_mono (P.cuts_grow ((le_max_left _ _).trans hu)))
  refine ⟨hit,?_⟩
  intro x hx
  have t : max a b ≤ u.r := (le_max_right _ _).trans hu
  obtain ⟨hf,hz,hg⟩ := h₁ u ((le_max_left _ _).trans t) x (interior_subset (hit hx))
  rw [data.gradientWithin_eq_gradient_of_mem_interior _ _ (hit hx)] at hg
  exact ⟨hf.trans (le_max_left _ _),hz.trans (le_max_left _ _),hg.trans (le_max_left _ _),
    (h₂ u ((le_max_right _ _).trans t) x hx).trans (le_max_right _ _)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
