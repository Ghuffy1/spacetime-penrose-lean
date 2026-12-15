module
public import JSPPenrose.LocalEndRicci
public import JSPPenrose.BothOuterHeights
import all JSPPenrose.BothOuterHeights
public import ProfileEstimates.UniformInteriorPenalty
import all ProfileEstimates.UniformInteriorPenalty
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Filter Set Metric Matrix Manifold SmoothCoordinateChart OuterAtlas
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A global source-to-weight ratio from actual tail bounds on both ends. -/
theorem two_end_global_source_ratio (c d:SmoothCoordinateChart M) (compact:∀ R T,IsCompact (twoEndTruncation c d R T))
    (ρ P:M→ℝ) (hρ:Continuous ρ) (hP:Continuous P) (hp:∀x,0<P x) (p:ℝ)
    (tails:∀ e∈({c,d}:Set (SmoothCoordinateChart M)), ∃ H≥(0:ℝ), ∃L>(0:ℝ), ∃r:ℝ, ∀ y:SpatialPoint,r<‖y‖ →
      ρ (e.chart.symm y)≤H*‖y‖^p ∧ L*‖y‖^p≤P (e.chart.symm y)) :
    ∃ A≥(0:ℝ),∀ x,ρ x≤A*P x := by
  have bound (e:SmoothCoordinateChart M) (he:e∈({c,d}:Set (SmoothCoordinateChart M))) :
      ∃ N≥(0:ℝ),∃ r:ℝ,∀x∈chartOuterTail e r,ρ x≤N*P x := by
    obtain ⟨H,hH,L,hL,r,ht⟩ := tails e he
    refine ⟨H/L,div_nonneg hH hL.le,r,?_⟩
    intro x hx
    have h := ht (e.chart x) hx.2
    rw [e.chart.left_inv hx.1] at h
    exact h.1.trans (by simpa only [←mul_assoc,div_mul_cancel₀ H hL.ne'] using mul_le_mul_of_nonneg_left h.2 (div_nonneg hH hL.le))
  obtain ⟨N,hn,r,hc⟩ := bound c (by simp)
  obtain ⟨L,hl,t,hd⟩ := bound d (by simp)
  let D := twoEndTruncation c d r t
  obtain ⟨B,hB⟩ := (compact r t).exists_bound_of_continuousOn
    ((hρ.div hP (fun x => (hp x).ne')).continuousOn)
  let A := max (max N L) B
  refine ⟨A,hn.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x
  by_cases h:x∈D
  · apply (div_le_iff₀ (hp x)).mp
    exact (le_abs_self _).trans ((show |ρ x / P x|≤B from hB x h).trans (le_max_right _ _))
  · rcases (show x∈chartOuterTail c r ∪ chartOuterTail d t by simpa only [D,twoEndTruncation,mem_compl_iff,not_not] using h) with hx|hx
    · exact (hc x hx).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hp _).le)
    · exact (hd x hx).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (hp _).le)

/-- One global Ricci-to-weight bound, uniform in all normalized charts. -/
theorem two_end_global_normal_ricci (c d:SmoothCoordinateChart M) (data:SmoothInitialData M)
    (compact:∀ R T,IsCompact (twoEndTruncation c d R T)) (P:M→ℝ) (hP:Continuous P) (hp:∀x,0<P x)
    (tail:∀ e∈({c,d}:Set (SmoothCoordinateChart M)),∃r>(0:ℝ),∃A≥(0:ℝ),
      ∀(a:SmoothCoordinateChart M)(x:SpatialPoint), x∈a.chart.target → a.chart.symm x∈chartOuterTail e r →
      a.metricInCoordinates data x=1 → |coordinateRicci (a.metricInCoordinates data) x 0 0|≤A*P (a.chart.symm x)) :
    ∃ U≥(0:ℝ),∀(a:SmoothCoordinateChart M)(x:SpatialPoint),x∈a.chart.target →
      a.metricInCoordinates data x=1 → fderiv ℝ (a.metricInCoordinates data) x=0 →
      |coordinateRicci (a.metricInCoordinates data) x 0 0|≤U*P (a.chart.symm x) := by
  obtain ⟨r,_,A,hA,hc⟩ := tail c (by simp)
  obtain ⟨t,_,L,hL,hd⟩ := tail d (by simp)
  let D := twoEndTruncation c d r t
  obtain ⟨_,_,_,_,H,hH,bg⟩ := exists_compact_normal_background_bounds data D (compact r t)
  obtain ⟨n,hn,hw⟩ := compact_positive_weight D (compact r t) P hP hp
  let U := max (max A L) (H*n)
  refine ⟨U,hA.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro a x hx hg hnorm
  by_cases h:a.chart.symm x∈D
  · have hric := (bg a x hx h hg hnorm).2.2 0
    have hscale : H ≤ H*n*P (a.chart.symm x) := by nlinarith only [mul_le_mul_of_nonneg_left (hw _ h) hH.le]
    exact (hric.trans hscale).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le)
  · rcases (show a.chart.symm x∈chartOuterTail c r ∪ chartOuterTail d t by simpa only [D,twoEndTruncation,mem_compl_iff,not_not] using h) with ht|ht
    · exact (hc a x hx ht hg).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hp _).le)
    · exact (hd a x hx ht hg).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (hp _).le)

private theorem weighted_square_of_power (β cap L r : ℝ) (hcap : 0≤cap) (hL:0<L) (hr:0<r)
    {u P : ℝ} (hu:|u|≤cap*r^(-β)) (hw:L*r^(-2*β)≤P) : u^2 ≤ (cap^2/L)*P := by
  have hsq := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs,mul_pow,←Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,show -β*(2:ℝ)=-2*β by ring] at hsq
  exact hsq.trans (by simpa only [←mul_assoc,div_mul_cancel₀ _ hL.ne'] using
    mul_le_mul_of_nonneg_left hw (div_nonneg (sq_nonneg cap) hL.le))

/-- Pointwise weighted capillary estimate on a single physical end; all constants
precede either truncation radius, and no lower height is assumed. -/
private theorem capillary_weighted_tail (c d:SmoothCoordinateChart M) (data:SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (base rate β B:ℝ) (hrate:0<rate) (hβ:0<β) (hβ1:β<1) (hB:0≤B)
    (ht:∀ x:SpatialPoint, base<‖x‖ → x∈c.chart.target) (hsr:c.chart.source⊆(𝓡∂ 3).interior M)
    (dc:TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1))
    (hK:∀ x:SpatialPoint, base<‖x‖ → c.tensorInCoordinates data x=0)
    (P:M→ℝ) (hP:∃L>(0:ℝ),∃r>(0:ℝ),∀y:SpatialPoint,r<‖y‖ → L*‖y‖^(-2*β)≤P (c.chart.symm y)) :
    ∃ m>(0:ℝ),∃ Q≥(0:ℝ), ∀ R≥m,∀T:ℝ,let D:=twoEndTruncation c d R T
      ∀(scale τ a:ℝ)(hs:0<scale),0<τ → ∀ F Z:M→ℝ,ContinuousOn F D →
      (∀p∈D,p∉interior D → F p=0) → (∀p∈D,|τ*F p|≤B) → SolvesFirstTrace D data F Z a scale τ hs →
      ∀p∈D,p∈chartOuterTail c m → (τ*F p)^2≤Q*P p := by
  obtain ⟨r,hr,_,C,hC,ann⟩ := two_end_capillary_power_annulus c d data hdis base rate β B hrate hβ hβ1 hB ht hsr dc hK
  obtain ⟨L,hL,q,hq,hw⟩ := hP
  let m := max (2*r) q
  refine ⟨m,(show 0<2*r by linarith).trans_le (le_max_left _ _),(C ^ 2) / L,div_nonneg (sq_nonneg _) hL.le,?_⟩
  intro R hR T D scale τ a hs hτ F Z hF hDir hcap eqn p hp hout
  let y := c.chart p
  have hm : m<‖y‖ := hout.2
  have hRr : 2*r≤R := (le_max_left _ _).trans hR
  have hRp : 0<R := by linarith
  have hyr : r<‖y‖ := by have h := (le_max_left (2*r) q).trans_lt hm; linarith
  have hyR : ‖y‖≤R := by
    by_contra! hn
    exact hp (Or.inl ⟨hout.1,hn⟩)
  have bound := ann R T hRr F Z a scale τ hs hτ hF hDir hcap eqn y hyr.le hyR
  have hpull : c.chart.symm y=p := c.chart.left_inv hout.1
  rw [hpull] at bound
  have upper : |τ*F p|≤C*‖y‖^(-β) := bound.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hRp.le _)) hC.le)
  have wt := hw y ((le_max_right _ _).trans_lt hm)
  rw [hpull] at wt
  exact weighted_square_of_power β C L ‖y‖ hC.le hL (hr.trans hyr) upper wt

end JSPPenrose.FixedProfileJet
