module
public import JSPPenrose.TwoEndHeight
public import TensorPathTrace
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Filter Set Metric Manifold SmoothCoordinateChart OuterAtlas FixedAxisFreezing
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem global_trace_budget (data : SmoothInitialData M) (S : Set M)
    (hS:IsCompact S) (hK:∀p∉S,data.secondFundamentalForm p=0) :
    ∃ B≥(0:ℝ), ∀ p,|data.intrinsicTrace data.secondFundamentalForm p|≤B := by
  let T := data.intrinsicTrace data.secondFundamentalForm
  have hcontinuous : Continuous T := continuous_iff_continuousAt.mpr fun _ =>
    (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt
  have hsupport : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro p hp
    by_contra hout
    apply hp
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [show T p = _ from data.intrinsicTrace_eq_sum data.secondFundamentalForm p
      (stdOrthonormalBasis ℝ (SpatialTangent p)),hK p hout]
    simp
  obtain ⟨B,hB⟩ := hcontinuous.norm.bddAbove_range_of_hasCompactSupport hsupport.norm
  exact ⟨max B 0,le_max_right _ _,fun p => (hB ⟨p,rfl⟩).trans (le_max_left _ _)⟩

private theorem exterior_tensor_vanishes (c d : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (S:Set M) (hK:∀p∉S,data.secondFundamentalForm p=0)
    (L:ℝ) (compactInside:S⊆twoEndTruncation c d L L) (x:SpatialPoint)
    (hx:x∈c.chart.target) (hL:L<‖x‖) : c.tensorInCoordinates data x=0 := by
  have hn : c.chart.symm x∉S := by
    intro h
    apply compactInside h
    left
    refine ⟨c.chart.map_target hx,?_⟩
    change L < ‖c.chart (c.chart.symm x)‖
    simpa only [c.chart.right_inv hx] using hL
  ext i j
  change data.secondFundamentalForm (c.chart.symm x) _ _ = 0
  rw [hK _ hn];rfl

/-- Both actual outer spheres have a single radius threshold and an intrinsic
height margin. Both compactness and the capillary budget follow from the
initial two-ended cut, compact tensor support and the physical first equation.
The truncation radii may subsequently be chosen independently. -/
theorem physical_dataAt_two_outer_heights (c d : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (r₁ r₂ rate β : ℝ) (hrate:0<rate)
    (hβ:0<β) (hβ₁:β<1) (S:Set M) (hS:IsCompact S) (hK:∀ p∉S,data.secondFundamentalForm p=0)
    (hc:{y:SpatialPoint | r₁≤‖y‖}⊆c.chart.target) (hd:{y:SpatialPoint | r₂≤‖y‖}⊆d.chart.target)
    (hcsrc:c.chart.source⊆(𝓡∂ 3).interior M) (hdsrc:d.chart.source⊆(𝓡∂ 3).interior M)
    (hcore:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r₁ r₂))
    (initial:IsCompact (twoEndTruncation c d r₁ r₂))
    (dc:TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1))
    (dd:TensorDecay 1 rate (fun x => d.metricInCoordinates data x-1)) :
    ∃ A≥(0:ℝ), ∀ (scale ε τ:ℝ) (hs:0<scale), 0<ε → 0<τ →
    ∃ R₀>(0:ℝ), ∀ R≥R₀, ∀ T≥R₀,
      let D := twoEndTruncation c d R T
      ∀ (t:ℝ) (F Z:M→ℝ) (a:ℝ), |a|≤1 → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D →
      (∀p∈D,p∉interior D ∩ (𝓡∂ 3).interior M → F p=0 ∧ Z p=0) →
      SolvesFirstTrace D (ProfileHomotopy.dataAt data t) F Z a scale τ hs →
      let estimate := fun (N:ℝ) (p:M) =>
        data.tangentNorm p (truncationGradient data D F p)≤A*N^(-(1+β))/τ ∧
        -ε/2<truncationHeight data D F Z scale hs p ∧ truncationHeight data D F Z scale hs p≤0
      (∀x:SpatialPoint, ‖x‖=R → estimate R (c.chart.symm x)) ∧
      (∀x:SpatialPoint, ‖x‖=T → estimate T (d.chart.symm x)) := by
  obtain ⟨B,hB,htrace⟩ := global_trace_budget data S hS hK
  obtain ⟨L,hL⟩ := (eventually_compact_subset_interior_twoEndTruncation c d hdis hcore hS).exists
  let base := max (max r₁ r₂) L
  have hb₁ : r₁≤base := (le_max_left _ _).trans (le_max_left _ _)
  have hb₂ : r₂≤base := (le_max_right _ _).trans (le_max_left _ _)
  have hbL : L≤base := le_max_right _ _
  have ht₁ (x:SpatialPoint) (h:base<‖x‖) := hc (hb₁.trans h.le)
  have ht₂ (x:SpatialPoint) (h:base<‖x‖) := hd (hb₂.trans h.le)
  have hk₁ (x:SpatialPoint) (h:base<‖x‖) := exterior_tensor_vanishes c d data hdis S hK L
    (hL.trans interior_subset) x (ht₁ x h) (hbL.trans_lt h)
  have hL' : S⊆twoEndTruncation d c L L := by rw [twoEndTruncation_comm];exact hL.trans interior_subset
  have hk₂ (x:SpatialPoint) (h:base<‖x‖) := exterior_tensor_vanishes d c data hdis.symm S hK L
    hL' x (ht₂ x h) (hbL.trans_lt h)
  obtain ⟨Ac,hAc,h1⟩ := strict_two_end_outer_height c d data hdis base rate β B hrate hβ hβ₁ hB ht₁ hcsrc dc hk₁
  obtain ⟨Ad,hAd,h2⟩ := strict_two_end_outer_height d c data hdis.symm base rate β B hrate hβ hβ₁ hB ht₂ hdsrc dd hk₂
  let A := max Ac Ad
  refine ⟨A,hAc.trans (le_max_left _ _),?_⟩
  intro scale ε τ hs hε hτ
  obtain ⟨m₁,hm₁⟩ := Filter.eventually_atTop.1 (h1 scale ε τ hs hε hτ)
  obtain ⟨m₂,hm₂⟩ := Filter.eventually_atTop.1 (h2 scale ε τ hs hε hτ)
  let R₀ := max 1 (max m₁ m₂)
  have hR₀ : 0<R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R₀,hR₀,?_⟩
  intro R hR T hT D t F Z a ha hF hDir hfirst estimate
  have actual := first_trace_on_tensor_path D data F Z t a scale τ hs hfirst
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c d initial hc hd
  have hcoeff : |a*ProfileHomotopy.tensorFactor t|≤1 := by
    rw [abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg t)]
    simpa only [one_mul] using mul_le_mul ha (ProfileHomotopy.tensorFactor_le_one t) (ProfileHomotopy.tensorFactor_nonneg t) zero_le_one
  have cap (p:M) (hp:p∈D) : |τ*F p|≤B :=
    (classical_capillary_bound D data F Z _ scale τ B hs hτ hB (fun x _ => htrace x) compact hF.continuousOn
      (fun x hx hnx => (hDir x hx hnx).1) actual p hp).trans ((mul_le_mul_of_nonneg_right hcoeff hB).trans_eq (one_mul B))
  have face (p:M) (hp:p∈D) (hn:p∉interior D) := hDir p hp (fun h => hn h.1)
  have q1 := hm₁ R ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) T F Z _ hF face cap actual
  have q2 := hm₂ T ((le_max_right _ _).trans ((le_max_right _ _).trans hT)) R F Z (a*ProfileHomotopy.tensorFactor t)
  rw [twoEndTruncation_comm] at q2
  have q2' := q2 hF face cap actual
  constructor
  · intro x hx
    obtain ⟨hn,ht⟩ := q1 x hx
    exact ⟨hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hR₀.trans_le hR).le _)) hτ.le),ht⟩
  · intro x hx
    obtain ⟨hn,ht⟩ := q2' x hx
    exact ⟨hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hR₀.trans_le hT).le _)) hτ.le),ht⟩

end JSPPenrose.FixedProfileJet
