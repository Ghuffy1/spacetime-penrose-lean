module
public import JSPPenrose.TwoEndWeights
import all JSPPenrose.TwoEndWeights
import all JSPPenrose.BothOuterHeights
import all ProfileEstimates.UniformInteriorPenalty
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Filter Set Metric Matrix Manifold SmoothCoordinateChart OuterAtlas
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A single penalty base coefficient gives the normal-contact margins on the
whole family of two-ended truncations. Radius, graph, homotopy and scale are
chosen afterwards. -/
theorem two_end_uniform_normal_penalty (c d : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (r₁ r₂ rate β : ℝ) (hrate:0<rate)
    (hβ:0<β) (hβ₁:β<1) (S:Set M) (hS:IsCompact S) (hK:∀ p∉S,data.secondFundamentalForm p=0)
    (hc:{y:SpatialPoint | r₁≤‖y‖}⊆c.chart.target) (hd:{y:SpatialPoint | r₂≤‖y‖}⊆d.chart.target)
    (hcsrc:c.chart.source⊆(𝓡∂ 3).interior M) (hdsrc:d.chart.source⊆(𝓡∂ 3).interior M)
    (hcore:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r₁ r₂))
    (initial:IsCompact (twoEndTruncation c d r₁ r₂))
    (dc:TensorDecay 2 rate (fun x => c.metricInCoordinates data x-1))
    (dd:TensorDecay 2 rate (fun x => d.metricInCoordinates data x-1))
    (ρ P₀ P₁:M→ℝ) (hρ:Continuous ρ) (h₀:Continuous P₀) (h₁:Continuous P₁)
    (p₀:∀x,0<P₀ x) (p₁:∀x,0<P₁ x)
    (w₀:∀ e∈({c,d}:Set (SmoothCoordinateChart M)),∃H≥(0:ℝ),∃L>(0:ℝ),∃r:ℝ,∀y:SpatialPoint,r<‖y‖ →
      ρ (e.chart.symm y)≤H*‖y‖^(-(4:ℝ)) ∧ L*‖y‖^(-(4:ℝ))≤P₀ (e.chart.symm y))
    (w₁:∀ e∈({c,d}:Set (SmoothCoordinateChart M)),∃L>(0:ℝ),∃ r>(0:ℝ),∀y:SpatialPoint,r<‖y‖ →
      L*‖y‖^(-2*β)≤P₁ (e.chart.symm y)) :
    ∃ R₀>(0:ℝ),∃ k>(0:ℝ),∃ n≥(0:ℝ),∀ R≥R₀,∀ T≥R₀,
      let D:=twoEndTruncation c d R T
      ∀ (scale τ a b p:ℝ) (hs:0<scale), 0<τ → |a|≤1 → |b|≤1 → 0≤p →
      ∀ F Z:M→ℝ,ContinuousOn F D → (∀z∈D,z∉interior D ∩ (𝓡∂ 3).interior M → F z=0) →
      SolvesFirstTrace D data F Z a scale τ hs →
      ∀ chart:SmoothCoordinateChart M,∀x∈chart.chart.target, chart.chart.symm x∈D →
      chart.metricInCoordinates data x=1 → fderiv ℝ (chart.metricInCoordinates data) x=0 →
      let z:=chart.chart.symm x
      let N:=n*P₀ z
      (∀ i j l:SpatialIndex,|partialDerivative i (fun y => (b • chart.tensorInCoordinates data y) j l) x|≤N) ∧
      ρ z+(27+2*p)*tensorNormSq 1 (b • chart.tensorInCoordinates data x)+6*N < (k*(1+p))*P₀ z ∧
      p*(τ*F z)^2/8-coordinateRicci (chart.metricInCoordinates data) x 0 0 ≤ (k*(1+p))*P₁ z := by
  have compact (R T:ℝ) := isCompact_twoEndTruncation_of_one_cut (R:=R) (T:=T) c d initial hc hd
  obtain ⟨A,hA,hsource⟩ := two_end_global_source_ratio c d compact ρ P₀ hρ h₀ p₀ (-4) w₀
  obtain ⟨B,hB,n,hn,KT⟩ := exists_weighted_compact_tensor_bounds data S hS hK P₀ h₀ p₀
  obtain ⟨E,hE,hTrace⟩ := global_trace_budget data S hS hK
  obtain ⟨L,hL⟩ := (eventually_compact_subset_interior_twoEndTruncation c d hdis hcore hS).exists
  let base:=max 1 (max (max r₁ r₂) L)
  have hbase : 0<base := zero_lt_one.trans_le (le_max_left _ _)
  have hb₁ : r₁≤base := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb₂ : r₂≤base := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hbL : L≤base := (le_max_right _ _).trans (le_max_right _ _)
  have ht₁ (x:SpatialPoint) (h:base<‖x‖) := hc (hb₁.trans h.le)
  have ht₂ (x:SpatialPoint) (h:base<‖x‖) := hd (hb₂.trans h.le)
  obtain ⟨U,hU,hRic⟩ := two_end_global_normal_ricci c d data compact P₁ h₁ p₁ (by
    intro e he
    rcases (show e=c ∨ e=d by simpa using he) with rfl|rfl
    · exact local_normalized_ricci_penalty e data base rate β hbase hrate hβ hβ₁ ht₁ dc P₁ (w₁ e he)
    · exact local_normalized_ricci_penalty e data base rate β hbase hrate hβ hβ₁ ht₂ dd P₁ (w₁ e he))
  have hk₁ (x:SpatialPoint) (h:base<‖x‖) := exterior_tensor_vanishes c d data hdis S hK L
    (hL.trans interior_subset) x (ht₁ x h) (hbL.trans_lt h)
  have hL' : S⊆twoEndTruncation d c L L := by rw [twoEndTruncation_comm];exact hL.trans interior_subset
  have hk₂ (x:SpatialPoint) (h:base<‖x‖) := exterior_tensor_vanishes d c data hdis.symm S hK L hL' x (ht₂ x h) (hbL.trans_lt h)
  obtain ⟨m,hm,Qc,hQc,wc⟩ := capillary_weighted_tail c d data hdis base rate β E hrate hβ hβ₁ hE ht₁ hcsrc
    (tensorDecay_mono_order (by norm_num) dc) hk₁ P₁ (w₁ c (by simp))
  obtain ⟨t,ht,Qd,hQd,wd⟩ := capillary_weighted_tail d c data hdis.symm base rate β E hrate hβ hβ₁ hE ht₂ hdsrc
    (tensorDecay_mono_order (by norm_num) dd) hk₂ P₁ (w₁ d (by simp))
  let coreCut := twoEndTruncation c d m t
  obtain ⟨i,hi,coreW⟩ := compact_positive_weight coreCut (compact m t) P₁ h₁ p₁
  let Q:=max (E^2*i) (max Qc Qd)
  have hQ : 0≤Q := (mul_nonneg (sq_nonneg _) hi.le).trans (le_max_left _ _)
  obtain ⟨k,hk,margin⟩ := uniform_margins_algebra A B n Q U hA hB hn hQ hU
  refine ⟨max m t,hm.trans_le (le_max_left _ _),k,hk,n,hn,?_⟩
  intro R hR T hT D scale τ a b p hs hτ ha hb hp F Z hf hDir eqn chart x hx hxD hg hnorm z N
  have face (y:M)(hy:y∈D)(h:y∉interior D) := hDir y hy (fun h' => h h'.1)
  have cap (y:M)(hy:y∈D) : |τ*F y|≤E :=
    (classical_capillary_bound D data F Z a scale τ E hs hτ hE (fun q _ => hTrace q) (compact R T) hf hDir eqn y hy).trans
      ((mul_le_mul_of_nonneg_right ha hE).trans_eq (one_mul _))
  have hsquare : (τ*F z)^2≤Q*P₁ z := by
    by_cases hmem:z∈coreCut
    · have hsq : (τ*F z)^2≤E^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap z hxD) 2
      have hmul : E^2≤(E^2*i)*P₁ z := by nlinarith only [mul_le_mul_of_nonneg_left (coreW z hmem) (sq_nonneg E)]
      exact (hsq.trans hmul).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p₁ z).le)
    · rcases (show z ∈ chartOuterTail c m ∪ chartOuterTail d t by simpa only [coreCut,twoEndTruncation,mem_compl_iff,not_not] using hmem) with hz|hz
      · have hh := wc R ((le_max_left _ _).trans hR) T scale τ a hs hτ F Z hf face cap eqn z hxD hz
        exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (p₁ z).le)
      · have hh := wd T ((le_max_right _ _).trans hT) R scale τ a hs hτ F Z
        rw [twoEndTruncation_comm] at hh
        exact (hh hf face cap eqn z hxD hz).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (p₁ z).le)
  obtain ⟨hKbase,hpartials⟩ := KT chart x hx hg hnorm b hb
  exact ⟨hpartials,margin p (P₀ z) (P₁ z) (ρ z) _ (τ*F z) _ hp (p₀ z) (p₁ z)
    (hsource z) hKbase hsquare (hRic chart x hx hg hnorm)⟩
end JSPPenrose.FixedProfileJet
