module
public import JSPPenrose.TwoEndWeights
public import JSPPenrose.TwoEndSmoothWeights
public import JSPPenrose.DecayPowers
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Filter Set Metric Manifold SmoothCoordinateChart OuterAtlas
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A positive multiple of the fourth-order decay weight lies below one quarter of
a prepared constraint margin. The multiplier is chosen on the full double. -/
theorem two_end_source_below_prepared_margin (c d:SmoothCoordinateChart M)
    (hdis:Disjoint c.chart.source d.chart.source) (r t:ℝ)
    (hc:{y:SpatialPoint | r≤‖y‖}⊆c.chart.target) (hd:{y:SpatialPoint | t≤‖y‖}⊆d.chart.target)
    (core:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r t))
    (initial:IsCompact (twoEndTruncation c d r t))
    (m:M→ℝ) (hm:Continuous m) (positive:∀x,0<m x)
    (marginTail:∀e∈({c,d}:Set (SmoothCoordinateChart M)),∃L>(0:ℝ),∃s:ℝ,∀y:SpatialPoint,
      s<‖y‖ → L*‖y‖^(-(4:ℝ))≤m (e.chart.symm y)) :
    let b := max 1 (max r t)
    let P₀ := twoEndWeight c d b 4
    ∃ κ>(0:ℝ),κ≤1 ∧
      let ρ:=fun x => κ*P₀ x
      ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ρ ∧ (∀x,0<ρ x ∧ ρ x≤m x/4) ∧
      (∀x∈twoEndTruncation c d r t,ρ x=κ) ∧
      ∀e∈({c,d}:Set (SmoothCoordinateChart M)),DerivativeDecay 2 4 (ρ ∘ e.chart.symm) ∧
        ∀y:SpatialPoint,b+1<‖y‖ →
          (κ*(2:ℝ)^(-(4/2:ℝ)))*‖y‖^(-(4:ℝ))≤ρ (e.chart.symm y) ∧
            ρ (e.chart.symm y)≤κ*‖y‖^(-(4:ℝ)) := by
  intro b P₀
  have hr:r≤b := (le_max_left _ _).trans (le_max_right _ _)
  have ht:t≤b := (le_max_right _ _).trans (le_max_right _ _)
  have hb:0≤b := zero_le_one.trans (le_max_left _ _)
  have smooth := twoEndWeight_contMDiff c d hdis r t b 4 hr ht core
  have tails (e:SmoothCoordinateChart M) (he:e∈({c,d}:Set (SmoothCoordinateChart M))) :=
    twoEndWeight_tail c d hdis e he b 4 hb (by norm_num) (by
      intro y hy
      rcases (show e=c ∨ e=d by simpa using he) with rfl|rfl
      · exact hc (hr.trans hy.le)
      · exact hd (ht.trans hy.le))
  have compact (R T:ℝ) := isCompact_twoEndTruncation_of_one_cut (R:=R) (T:=T) c d initial hc hd
  obtain ⟨A,hA,ratio⟩ := two_end_global_source_ratio c d compact P₀ m smooth.continuous hm positive (-4) (by
    intro e he
    obtain ⟨L,hL,s,hmL⟩ := marginTail e he
    refine ⟨1,zero_le_one,L,hL,max (b+1) s,?_⟩
    intro y hy
    exact ⟨by simpa only [one_mul] using ((tails e he).2 y ((le_max_left _ _).trans_lt hy)).2.2,
      hmL y ((le_max_right _ _).trans_lt hy)⟩)
  let B:=max 1 A
  have hB:1≤B := le_max_left _ _
  have hBpos:0<B := zero_lt_one.trans_le hB
  let κ := 1/(4*B)
  have hκ:0<κ := one_div_pos.mpr (by positivity)
  have hκ₁:κ≤1 := (div_le_iff₀ (show 0<4*B by positivity)).mpr (by linarith)
  refine ⟨κ,hκ,hκ₁,?_⟩
  intro ρ
  refine ⟨contMDiff_const.mul smooth,?_,?_,?_⟩
  · intro x
    refine ⟨mul_pos hκ (twoEndWeight_range c d b 4 (by norm_num) x).1,?_⟩
    have upper : P₀ x≤B*m x := (ratio x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 A) (positive x).le)
    change κ*P₀ x≤m x/4
    calc κ*P₀ x ≤ κ*(B*m x) := mul_le_mul_of_nonneg_left upper hκ.le
         _ = m x/4 := by dsimp only [κ];field_simp
  · intro x hx
    change κ*(twoEndWeight c d b 4 x)=κ
    rw [twoEndWeight_one_on_initial_cut c d hdis r t b 4 hr ht hx,mul_one]
  · intro e he
    have euc := (euclideanDecayWeight_derivativeDecay 4 (by norm_num)).const_smul κ 0
      (fun _ _ => ((euclideanDecayWeight_contDiff 4).of_le (by simp)).contDiffAt)
    refine ⟨euc.congr_tail (b+1) (fun y hy => ?_),?_⟩
    · change κ*euclideanDecayWeight 4 y=κ*twoEndWeight c d b 4 (e.chart.symm y)
      rw [((tails e he).2 y hy).1]
    · intro y hy
      obtain ⟨_,hlow,hup⟩ := (tails e he).2 y hy
      exact ⟨by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlow hκ.le,
        mul_le_mul_of_nonneg_left hup hκ.le⟩

/-- The two quantitative weight inputs of the radius-uniform normal penalty
hold for the constructed profiles and any positive scalar multiple of P₀. -/
theorem physical_two_end_penalty_tail_inputs (c d:SmoothCoordinateChart M)
    (hdis:Disjoint c.chart.source d.chart.source) (r t β κ:ℝ) (hβ:0<β) (hκ:0≤κ)
    (hc:{y:SpatialPoint | r≤‖y‖}⊆c.chart.target) (hd:{y:SpatialPoint | t≤‖y‖}⊆d.chart.target)
    (core:(c.chart.source ∪ d.chart.source)ᶜ⊆interior (twoEndTruncation c d r t)) :
    let b:=max 1 (max r t)
    let P₀:=twoEndWeight c d b 4
    let P₁:=twoEndWeight c d b (2*β)
    let ρ:=fun x => κ*P₀ x
    (∀ e∈({c,d}:Set (SmoothCoordinateChart M)),∃H≥(0:ℝ),∃L>(0:ℝ),∃s:ℝ,∀y:SpatialPoint,s<‖y‖ →
      ρ (e.chart.symm y)≤H*‖y‖^(-(4:ℝ)) ∧ L*‖y‖^(-(4:ℝ))≤P₀ (e.chart.symm y)) ∧
    (∀ e∈({c,d}:Set (SmoothCoordinateChart M)),∃L>(0:ℝ),∃s>(0:ℝ),∀y:SpatialPoint,s<‖y‖ →
      L*‖y‖^(-2*β)≤P₁ (e.chart.symm y)) := by
  intro b P₀ P₁ ρ
  obtain ⟨_,_,_,_,tails⟩ := physical_two_end_penalty_weights c d hdis r t β hβ hc hd core
  have hb:1≤b := le_max_left _ _
  constructor
  · intro e he
    refine ⟨κ,hκ,(2:ℝ)^(-(4/2:ℝ)),by positivity,b+1,?_⟩
    intro y hy
    obtain ⟨hl,hu,_⟩ := (tails e he).2.2 y hy
    exact ⟨mul_le_mul_of_nonneg_left hu hκ,hl⟩
  · intro e he
    exact ⟨(2:ℝ)^(-((2*β)/2)),by positivity,b+1,by linarith,fun y hy => ((tails e he).2.2 y hy).2.2.1⟩

end JSPPenrose.FixedProfileJet
