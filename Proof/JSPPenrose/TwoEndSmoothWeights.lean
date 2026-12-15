module
public import TwoEndedOuterSpherePatch
public import JSPPenrose.PositiveDecayDerivatives
public import JSPPenrose.ExteriorRadialBarrier
@[expose] public section
noncomputable section
namespace JSPPenrose.OuterAtlas
open Filter Set Metric Manifold SmoothCoordinateChart
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def radiusStep (base : ℝ) (y : SpatialPoint) := Real.smoothTransition (‖y‖^2-base^2)
def weightProfile (base q : ℝ) (y:SpatialPoint) :=
  euclideanDecayWeight q y+(1-radiusStep base y)*(1-euclideanDecayWeight q y)
private theorem profile_contDiff (base q:ℝ) : ContDiff ℝ ∞ (weightProfile base q) := by
  have hS : ContDiff ℝ ∞ (radiusStep base) := Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  exact (euclideanDecayWeight_contDiff q).add ((contDiff_const.sub hS).mul (contDiff_const.sub (euclideanDecayWeight_contDiff q)))
private theorem profile_inner (base q:ℝ) (y:SpatialPoint) (h:‖y‖≤base) : weightProfile base q y=1 := by
  have hb : ‖y‖^2-base^2≤0 := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [weightProfile,radiusStep,Real.smoothTransition.zero_of_nonpos hb,sub_zero,one_mul]
  ring
private theorem profile_outer (base q:ℝ) (hb:0≤base) (y:SpatialPoint) (h:base+1<‖y‖) :
    weightProfile base q y=euclideanDecayWeight q y := by
  have harg : 1≤‖y‖^2-base^2 := by nlinarith only [hb, pow_le_pow_left₀ (add_nonneg hb zero_le_one) h.le 2]
  simp [weightProfile,radiusStep,Real.smoothTransition.one_of_one_le harg]
private theorem profile_range (b q:ℝ) (hq:0≤q) (y:SpatialPoint) : 0<weightProfile b q y ∧ weightProfile b q y≤1 := by
  have hp := euclideanDecayWeight_pos q y
  have h1 := euclideanDecayWeight_le_one q hq y
  have hs : 0≤radiusStep b y := Real.smoothTransition.nonneg _
  have ht : radiusStep b y≤1 := Real.smoothTransition.le_one _
  constructor
  · exact add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h1))
  · dsimp only [weightProfile]
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr h1)]
private theorem profile_radial (base q:ℝ) {x y:SpatialPoint} (h:‖x‖=‖y‖) : weightProfile base q x=weightProfile base q y := by
  simp only [weightProfile,radiusStep,euclideanDecayWeight,h]

/-- One on the compact core and a common radial model on both ends. -/
def twoEndWeight (c d:SmoothCoordinateChart M) (base q:ℝ) (p:M) : ℝ := by
  classical
  exact if p∈c.chart.source then weightProfile base q (c.chart p)
    else if p∈d.chart.source then weightProfile base q (d.chart p) else 1

private theorem on_first (c d:SmoothCoordinateChart M) (b q:ℝ) {p:M} (h:p∈c.chart.source) :
    twoEndWeight c d b q p=weightProfile b q (c.chart p) := by
  classical
  simp [twoEndWeight,h]
private theorem on_second (c d:SmoothCoordinateChart M) (hd:Disjoint c.chart.source d.chart.source) (b q:ℝ)
    {p:M} (h:p∈d.chart.source) : twoEndWeight c d b q p=weightProfile b q (d.chart p) := by
  classical
  simp [twoEndWeight,h,Set.disjoint_left.mp hd.symm h]

/-- Identical radial profiles on reflection-related end charts give an even weight. -/
theorem twoEndWeight_reflection (c d:SmoothCoordinateChart M) (hd:Disjoint c.chart.source d.chart.source)
    (J:M→M) (h₁:∀p,J p∈c.chart.source ↔ p∈d.chart.source) (h₂:∀p,J p∈d.chart.source ↔ p∈c.chart.source)
    (hr₁:∀p∈c.chart.source,‖d.chart (J p)‖=‖c.chart p‖)
    (hr₂:∀p∈d.chart.source,‖c.chart (J p)‖=‖d.chart p‖) (b q:ℝ) (p:M) :
    twoEndWeight c d b q (J p)=twoEndWeight c d b q p := by
  classical
  by_cases hc:p∈c.chart.source
  · rw [on_second c d hd b q ((h₂ p).mpr hc),on_first c d b q hc]
    exact profile_radial _ _ (hr₁ p hc)
  by_cases h:p∈d.chart.source
  · rw [on_first c d b q ((h₁ p).mpr h),on_second c d hd b q h]
    exact profile_radial _ _ (hr₂ p h)
  · simp only [twoEndWeight,h₁ p,h₂ p,if_neg hc,if_neg h]

theorem twoEndWeight_range (c d:SmoothCoordinateChart M) (base q:ℝ) (hq:0≤q) (p:M) :
    0<twoEndWeight c d base q p ∧ twoEndWeight c d base q p≤1 := by
  classical
  unfold twoEndWeight
  split_ifs <;> first | exact profile_range _ _ hq _ | exact ⟨zero_lt_one,le_rfl⟩

theorem twoEndWeight_contMDiff (c d:SmoothCoordinateChart M) (hd:Disjoint c.chart.source d.chart.source)
    (r t base q:ℝ) (hr:r≤base) (ht:t≤base)
    (core:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r t)) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (twoEndWeight c d base q) := by
  classical
  intro p
  by_cases hc:p∈c.chart.source
  · apply ((profile_contDiff base q).contMDiff.contMDiffAt.comp p
      ((c.chart_smooth p hc).contMDiffAt (c.chart.open_source.mem_nhds hc))).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem (c.chart.open_source.mem_nhds hc) (fun _ h => on_first c d base q h)
  by_cases he:p∈d.chart.source
  · apply ((profile_contDiff base q).contMDiff.contMDiffAt.comp p
      ((d.chart_smooth p he).contMDiffAt (d.chart.open_source.mem_nhds he))).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem (d.chart.open_source.mem_nhds he) (fun _ h => on_second c d hd base q h)
  · have hp := core (show p∈(c.chart.source ∪ d.chart.source)ᶜ from fun h => h.elim hc he)
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (1:ℝ)) p from contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with x hx
    by_cases hxc:x∈c.chart.source
    · exact (on_first c d base q hxc).trans (profile_inner _ _ _ ((le_of_not_gt (fun h => hx (Or.inl ⟨hxc,h⟩))).trans hr))
    by_cases hxd:x∈d.chart.source
    · exact (on_second c d hd base q hxd).trans (profile_inner _ _ _ ((le_of_not_gt (fun h => hx (Or.inr ⟨hxd,h⟩))).trans ht))
    · simp [twoEndWeight,hxc,hxd]

/-- Each individual end has the claimed lower and upper powers and derivative
bounds through order two. Near every point of the core the weight is constant. -/
theorem twoEndWeight_tail (c d:SmoothCoordinateChart M) (hdis:Disjoint c.chart.source d.chart.source)
    (e:SmoothCoordinateChart M) (he:e∈({c,d}:Set (SmoothCoordinateChart M))) (base q:ℝ) (hb:0≤base) (hq:0≤q)
    (target:∀ y:SpatialPoint,base<‖y‖ → y∈e.chart.target) :
    DerivativeDecay 2 q (twoEndWeight c d base q ∘ e.chart.symm) ∧
      ∀y:SpatialPoint,base+1<‖y‖ →
        twoEndWeight c d base q (e.chart.symm y)=euclideanDecayWeight q y ∧
        (2:ℝ)^(-(q/2))*‖y‖^(-q)≤twoEndWeight c d base q (e.chart.symm y) ∧
        twoEndWeight c d base q (e.chart.symm y)≤‖y‖^(-q) := by
  have htail (y:SpatialPoint) (h:base+1<‖y‖) : twoEndWeight c d base q (e.chart.symm y)=euclideanDecayWeight q y := by
    have hx := target y (by linarith)
    rcases (show e=c ∨ e=d by simpa using he) with rfl|rfl
    · rw [on_first _ _ _ _ (e.chart.map_target hx),e.chart.right_inv hx]
      exact profile_outer _ _ hb y h
    · rw [on_second _ _ hdis _ _ (e.chart.map_target hx),e.chart.right_inv hx]
      exact profile_outer _ _ hb y h
  refine ⟨(euclideanDecayWeight_derivativeDecay q hq).congr_tail (base+1) (fun y hy => (htail y hy).symm),?_⟩
  intro y hy
  have hone : 1≤‖y‖ := by linarith
  exact ⟨htail y hy,(euclideanDecayWeight_lower_bound q hq y hone).trans_eq (htail y hy).symm,
    (htail y hy).le.trans (euclideanDecayWeight_le_rpow q hq y (zero_lt_one.trans_le hone))⟩

theorem twoEndWeight_one_on_initial_cut (c d:SmoothCoordinateChart M) (hd:Disjoint c.chart.source d.chart.source)
    (r t base q:ℝ) (hr:r≤base) (ht:t≤base) {x:M} (hx:x∈twoEndTruncation c d r t) :
    twoEndWeight c d base q x=1 := by
  classical
  by_cases hxc:x∈c.chart.source
  · exact (on_first c d base q hxc).trans (profile_inner _ _ _ ((le_of_not_gt (fun h => hx (Or.inl ⟨hxc,h⟩))).trans hr))
  by_cases hxd:x∈d.chart.source
  · exact (on_second c d hd base q hxd).trans (profile_inner _ _ _ ((le_of_not_gt (fun h => hx (Or.inr ⟨hxd,h⟩))).trans ht))
  · simp [twoEndWeight,hxc,hxd]

/-- The manuscript's two penalty weights are simultaneously positive, smooth,
constant on the initial compact core, and comparable to the stated powers
on both ends, with differentiated estimates. -/
theorem physical_two_end_penalty_weights (c d:SmoothCoordinateChart M) (hdis:Disjoint c.chart.source d.chart.source)
    (r t β:ℝ) (hβ:0<β) (hc:{y:SpatialPoint | r≤‖y‖}⊆c.chart.target) (hd:{y:SpatialPoint | t≤‖y‖}⊆d.chart.target)
    (core:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r t)) :
    let b:=max 1 (max r t)
    let P₀:=twoEndWeight c d b 4
    let P₁:=twoEndWeight c d b (2*β)
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ P₀ ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ P₁ ∧
    (∀p, (0<P₀ p ∧ P₀ p≤1) ∧ (0<P₁ p ∧ P₁ p≤1)) ∧
    (∀p∈(c.chart.source ∪ d.chart.source)ᶜ, P₀ =ᶠ[𝓝 p] (fun _ => 1) ∧ P₁ =ᶠ[𝓝 p] (fun _ => 1)) ∧
    ∀e∈({c,d}:Set (SmoothCoordinateChart M)), DerivativeDecay 2 4 (P₀ ∘ e.chart.symm) ∧
      DerivativeDecay 2 (2*β) (P₁ ∘ e.chart.symm) ∧ ∀y:SpatialPoint,b+1<‖y‖ →
        (2:ℝ)^(-(4/2:ℝ))*‖y‖^(-(4:ℝ))≤P₀ (e.chart.symm y) ∧ P₀ (e.chart.symm y)≤‖y‖^(-(4:ℝ)) ∧
        (2:ℝ)^(-((2*β)/2))*‖y‖^(-2*β)≤P₁ (e.chart.symm y) ∧ P₁ (e.chart.symm y)≤‖y‖^(-2*β) := by
  intro b P₀ P₁
  have hr : r≤b := (le_max_left _ _).trans (le_max_right _ _)
  have ht : t≤b := (le_max_right _ _).trans (le_max_right _ _)
  have hb : 0≤b := zero_le_one.trans (le_max_left _ _)
  refine ⟨twoEndWeight_contMDiff c d hdis r t b 4 hr ht core,twoEndWeight_contMDiff c d hdis r t b (2*β) hr ht core,
    fun p => ⟨twoEndWeight_range c d b 4 (by norm_num) p,twoEndWeight_range c d b (2*β) (by positivity) p⟩,?_,?_⟩
  · intro p hp
    have nh := mem_interior_iff_mem_nhds.mp (core hp)
    exact ⟨Filter.eventuallyEq_of_mem nh (fun x hx => twoEndWeight_one_on_initial_cut c d hdis r t b 4 hr ht hx),
      Filter.eventuallyEq_of_mem nh (fun x hx => twoEndWeight_one_on_initial_cut c d hdis r t b (2*β) hr ht hx)⟩
  · intro e he
    have target (y:SpatialPoint)(hy:b<‖y‖) : y∈e.chart.target := by
      rcases (show e=c ∨ e=d by simpa using he) with rfl|rfl
      · exact hc (hr.trans hy.le)
      · exact hd (ht.trans hy.le)
    obtain ⟨der₀,bd₀⟩ := twoEndWeight_tail c d hdis e he b 4 hb (by norm_num) target
    obtain ⟨der₁,bd₁⟩ := twoEndWeight_tail c d hdis e he b (2*β) hb (by positivity) target
    refine ⟨der₀,der₁,?_⟩
    intro y hy
    have h0 := (bd₀ y hy).2
    have h1 := (bd₁ y hy).2
    simpa only [neg_mul] using And.intro h0.1 (And.intro h0.2 h1)

end JSPPenrose.OuterAtlas
