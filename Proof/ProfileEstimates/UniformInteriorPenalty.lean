module

public import ProfileEstimates.EndRicciPenalty
public import ProfileEstimates.NormalBackgroundBounds
public import ProfileEstimates.PowerEndBarrier

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart Filter Set Manifold Matrix Bundle
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
private theorem compact_positive_weight (S : Set M) (hS : IsCompact S) (P : M → ℝ)
    (hP : Continuous P) (hp : ∀ z, 0 < P z) :
    ∃ n > (0:ℝ), ∀ z ∈ S, 1 ≤ n * P z := by
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn ((hP.inv₀ (fun z => (hp z).ne')).continuousOn)
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  have h : (P z)⁻¹ ≤ max 1 B := by
    apply le_trans _ (le_max_right _ _)
    have hu := hB z hz
    simpa only [Pi.inv_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp z))] using hu
  simpa only [inv_mul_cancel₀ (hp z).ne'] using mul_le_mul_of_nonneg_right h (hp z).le

omit [ConnectedSpace M] in
/-- Weighted tensor bounds chosen before every chart and multiplier. Outside
the compact support the actual coordinate tensor vanishes on a neighborhood. -/
theorem exists_weighted_compact_tensor_bounds (data : SmoothInitialData M)
    (S : Set M) (hS : IsCompact S) (hK : ∀ z ∉ S, data.secondFundamentalForm z = 0)
    (P : M → ℝ) (hP : Continuous P) (hpos : ∀ z, 0 < P z) :
    ∃ B ≥ (0:ℝ), ∃ N ≥ (0:ℝ), ∀ c : SmoothCoordinateChart M, ∀ x ∈ c.chart.target,
      c.metricInCoordinates data x = 1 → fderiv ℝ (c.metricInCoordinates data) x = 0 →
      ∀ b : ℝ, |b| ≤ 1 →
      tensorNormSq 1 (b • c.tensorInCoordinates data x) ≤ B*P (c.chart.symm x) ∧
      ∀ i j k : SpatialIndex, |partialDerivative i (fun y => (b • c.tensorInCoordinates data y) j k) x|
        ≤ N*P (c.chart.symm x) := by
  obtain ⟨B,hB,N,hN,_,_,h⟩ := exists_compact_normal_background_bounds data S hS
  obtain ⟨n,hn,hw⟩ := compact_positive_weight S hS P hP hpos
  refine ⟨B*n,by positivity,N*n,by positivity,?_⟩
  intro c x hx hg hnorm b hb
  let z := c.chart.symm x
  by_cases hS' : z ∈ S
  · obtain ⟨hbase,hD,_⟩ := h c x hx hS' hg hnorm
    have hPB : B ≤ B*n*P z := by nlinarith only [mul_le_mul_of_nonneg_left (hw z hS') hB.le]
    have hPN : N ≤ N*n*P z := by nlinarith only [mul_le_mul_of_nonneg_left (hw z hS') hN.le]
    refine ⟨le_trans ?_ (hbase.trans hPB),?_⟩
    · have hsq : b^2 ≤ 1 := by simpa using (sq_le_sq.mpr (hb.trans (le_abs_self _)) : b^2 ≤ (1:ℝ)^2)
      simp only [tensorNormSq_one,Matrix.smul_apply,smul_eq_mul,mul_pow]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (c.tensorInCoordinates data x i k))
    · intro i j k
      have hentry := c.chart.map_target hx
      have hcell := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
        (c.coordinateVector_smoothAt j hentry) (c.coordinateVector_smoothAt k hentry)
      have hi := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)
      have hreg : DifferentiableAt ℝ (fun y => c.tensorInCoordinates data y j k) x := by
        apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
        apply ContMDiffAt.contDiffAt
        apply (hcell.comp x hi).congr_of_eventuallyEq
        filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
        simp [tensorInCoordinates,c.coordinateVector_in_chart j hy,c.coordinateVector_in_chart k hy]
      change |partialDerivative i (fun y => b*c.tensorInCoordinates data y j k) x| ≤ _
      unfold partialDerivative
      rw [fderiv_const_mul hreg b]
      change |b * partialDerivative i (fun y => c.tensorInCoordinates data y j k) x| ≤ _
      rw [abs_mul]
      exact (by simpa only [one_mul] using mul_le_mul hb (hD i j k) (abs_nonneg _) zero_le_one :
        |b| * |partialDerivative i (fun y => c.tensorInCoordinates data y j k) x| ≤ N).trans hPN
  · have hd : ∀ᶠ y in 𝓝 x, c.chart.symm y ∉ S :=
      c.chart.continuousAt_symm hx (hS.isClosed.isOpen_compl.mem_nhds hS')
    have hz (y : SpatialPoint) (hy : c.chart.symm y ∉ S) : c.tensorInCoordinates data y = 0 := by
      ext j k; simp [tensorInCoordinates,hK _ hy]
    have heq : b • c.tensorInCoordinates data x = 0 := by rw [hz x hS',smul_zero]
    refine ⟨?_,?_⟩
    · rw [heq,tensorNormSq_one]
      simp only [Matrix.zero_apply,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hB.le hn.le) (hpos z).le
    · intro i j k
      have hj : (fun y => (b • c.tensorInCoordinates data y) j k) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hd] with y hy; simp [hz y hy]
      unfold partialDerivative
      rw [hj.fderiv_eq]
      simpa using mul_nonneg (mul_nonneg hN.le hn.le) (hpos z).le



/-- A continuous source of order at most `r⁻⁴` has a global upper ratio
against any positive continuous weight bounded below by that order. -/
theorem exists_source_ratio_of_fourth_power_end (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty) (ρ P : M → ℝ)
    (hρ : Continuous ρ) (hP : Continuous P) (hpos : ∀ z, 0 < P z)
    (hsource : ∃ H ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      ρ (e.chart.symm y) ≤ H*‖y‖^(-(4:ℝ)))
    (hweight : ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      L*‖y‖^(-(4:ℝ)) ≤ P (e.chart.symm y)) :
    ∃ A ≥ (0:ℝ), ∀ z, ρ z ≤ A*P z := by
  obtain ⟨H,hH,r,_,hsrc⟩ := hsource
  obtain ⟨L,hL,t,_,hwt⟩ := hweight
  let q := max (max e.radius r) t
  have heq : e.radius ≤ q := (le_max_left ..).trans (le_max_left ..)
  have hrq : r ≤ q := (le_max_right ..).trans (le_max_left ..)
  have htq : t ≤ q := le_max_right ..
  let V := (e.outerTail q)ᶜ
  have hV : IsCompact V := e.isCompact_compl_outerTail data hdecay hcore heq
  have hratio : Continuous (fun z => ρ z / P z) := hρ.div hP (fun z => (hpos z).ne')
  obtain ⟨B,hB⟩ := hV.exists_bound_of_continuousOn hratio.continuousOn
  let A := max (H/L) B
  refine ⟨A,(div_nonneg hH hL.le).trans (le_max_left ..),?_⟩
  intro z
  by_cases hz : z ∈ V
  · apply (div_le_iff₀ (hpos z)).mp
    have h := hB z hz
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_right ..))
  · have hz' : z ∈ e.outerTail q := by simpa only [V,mem_compl_iff,not_not] using hz
    obtain ⟨y,hy,rfl⟩ := hz'
    change q < ‖y‖ at hy
    calc ρ _ ≤ H*‖y‖^(-(4:ℝ)) := hsrc y (hrq.trans_lt hy)
         _ ≤ (H/L)*P (e.chart.symm y) := by
           have h := mul_le_mul_of_nonneg_left (hwt y (htq.trans_lt hy)) (div_nonneg hH hL.le)
           rwa [← mul_assoc,div_mul_cancel₀ _ hL.ne'] at h
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (hpos _).le

/-- The squared capillary forcing is bounded by a fixed multiple of the
positive weight on every sufficiently large classical Dirichlet truncation. -/
theorem exists_weighted_capillary_forcing (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty)
    (S : Set M) (hS : IsCompact S) (hK : ∀ z ∉ S, data.secondFundamentalForm z = 0)
    (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) (P : M → ℝ) (hP : Continuous P)
    (hpos : ∀ z, 0 < P z) (hweight : ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-2*β) ≤ P (e.chart.symm y)) :
    ∃ R₀ > (0:ℝ), ∃ Q ≥ (0:ℝ), ∀ R : ℝ, R₀ ≤ R → let D := (e.outerTail R)ᶜ
      ∀ (scale τ a : ℝ) (hs : 0 < scale), 0 < τ → |a| ≤ 1 → ∀ F Z : M → ℝ,
      ContinuousOn F D → (∀ z ∈ D, z ∉ interior D ∩ (𝓡∂ 3).interior M → F z = 0) →
      SolvesFirstTrace D data F Z a scale τ hs → ∀ z ∈ D, (τ*F z)^2 ≤ Q*P z := by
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
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hT (p : M) : |T p| ≤ B' := (hB ⟨p,rfl⟩).trans (le_max_left _ _)
  obtain ⟨r,hr,cap,hC,hpower⟩ :=
    classical_truncation_capillary_power_decay e data hdecay hcore S hS hK β hβ hβ₁
  obtain ⟨L,hL,t,_,hw⟩ := hweight
  let q := max (max e.radius r) t
  have heq : e.radius ≤ q := (le_max_left ..).trans (le_max_left ..)
  have hrq : r ≤ q := (le_max_right ..).trans (le_max_left ..)
  have htq : t ≤ q := le_max_right .. 
  let V := (e.outerTail q)ᶜ
  have hV := e.isCompact_compl_outerTail data hdecay hcore heq
  obtain ⟨n,hn,hwV⟩ := compact_positive_weight V hV P hP hpos
  let Q := max (B'^2*n) (cap^2 / L)
  have hQb : B'^2*n ≤ Q := le_max_left ..
  have hQc : cap^2 / L ≤ Q := le_max_right ..
  refine ⟨max (2*r) q,lt_of_lt_of_le (by linarith only [hr]) (le_max_left ..),Q,
    (mul_nonneg (sq_nonneg _) hn.le).trans hQb,?_⟩
  intro R hR D scale τ a hs hτ ha F Z hcont hDir heqn z hz
  have hRr := (le_max_left (2*r) q).trans hR
  have heR := heq.trans ((le_max_right (2*r) q).trans hR)
  have hRp : 0 < R := by linarith only [hr,hRr]
  by_cases hzV : z ∈ V
  · have hup := classical_capillary_bound D data F Z a scale τ B' hs hτ hB'
      (fun p _ => hT p) (e.isCompact_compl_outerTail data hdecay hcore heR)
      hcont hDir heqn z hz
    have habs := hup.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hB')
    have hsq : (τ*F z)^2 ≤ B'^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hB'] using habs)
    calc (τ*F z)^2 ≤ B'^2 := hsq
         _ ≤ (B'^2*n)*P z := by nlinarith only [mul_le_mul_of_nonneg_left (hwV z hzV) (sq_nonneg B')]
         _ ≤ _ := mul_le_mul_of_nonneg_right hQb (hpos z).le
  · have hz' : z ∈ e.outerTail q := by simpa only [V,mem_compl_iff,not_not] using hzV
    obtain ⟨y,hy,rfl⟩ := hz'
    change q < ‖y‖ at hy
    have hyR : ‖y‖ ≤ R := le_of_not_gt (fun hgt => hz ⟨y,hgt,rfl⟩)
    have hp := hpower R hRr scale τ a hs hτ F Z hcont hDir heqn y (hrq.trans hy.le) hyR
    have hY := Real.rpow_nonneg (norm_nonneg y) (-β)
    have hYR := Real.rpow_nonneg hRp.le (-β)
    have hyabs : |τ*F (e.chart.symm y)| ≤ cap*‖y‖^(-β) := calc
      _ ≤ |a| * cap*(‖y‖^(-β)-R^(-β)) := hp
      _ ≤ |a| * cap*‖y‖^(-β) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hYR) (mul_nonneg (abs_nonneg a) hC.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hC.le) hY
    have hsq : (τ*F (e.chart.symm y))^2 ≤ (cap*‖y‖^(-β))^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg hC.le hY)] using hyabs)
    have hpow : (‖y‖^(-β))^2 = ‖y‖^(-2*β) := by
      rw [sq,← Real.rpow_add (hr.trans (hrq.trans_lt hy))]
      congr 1
      ring
    calc (τ*F (e.chart.symm y))^2 ≤ (cap*‖y‖^(-β))^2 := hsq
         _ = cap^2*‖y‖^(-2*β) := by rw [mul_pow,hpow]
         _ ≤ (cap^2 / L)*P (e.chart.symm y) := by
           have h := mul_le_mul_of_nonneg_left (hw y (htq.trans_lt hy)) (div_nonneg (sq_nonneg cap) hL.le)
           rwa [← mul_assoc,div_mul_cancel₀ _ hL.ne'] at h
         _ ≤ _ := mul_le_mul_of_nonneg_right hQc (hpos _).le


private theorem global_normal_ricci_of_end (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty) (P : M → ℝ)
    (hP : Continuous P) (hpos : ∀ z, 0 < P z) (r A : ℝ) (hA : 0 ≤ A)
    (hend : ∀ c : SmoothCoordinateChart M, ∀ x ∈ c.chart.target,
      c.chart.symm x ∈ e.outerTail r → c.metricInCoordinates data x = 1 →
      |coordinateRicci (c.metricInCoordinates data) x 0 0| ≤ A*P (c.chart.symm x)) :
    ∃ U ≥ (0:ℝ), ∀ c : SmoothCoordinateChart M, ∀ x ∈ c.chart.target,
      c.metricInCoordinates data x = 1 → fderiv ℝ (c.metricInCoordinates data) x = 0 →
      |coordinateRicci (c.metricInCoordinates data) x 0 0| ≤ U*P (c.chart.symm x) := by
  let t := max e.radius r
  let D := (e.outerTail t)ᶜ
  have hD : IsCompact D := e.isCompact_compl_outerTail data hdecay hcore (le_max_left ..)
  obtain ⟨_,_,_,_,H,hH,h⟩ := exists_compact_normal_background_bounds data D hD
  obtain ⟨n,hn,hw⟩ := compact_positive_weight D hD P hP hpos
  refine ⟨max A (H*n),hA.trans (le_max_left ..),?_⟩
  intro c x hx hg hnorm
  by_cases hmem : c.chart.symm x ∈ D
  · have hric := (h c x hx hmem hg hnorm).2.2 0
    have hbound : H ≤ H*n*P (c.chart.symm x) := by
      nlinarith only [mul_le_mul_of_nonneg_left (hw _ hmem) hH.le]
    exact (hric.trans hbound).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hpos _).le)
  · have hout : c.chart.symm x ∈ e.outerTail t := by simpa only [D,mem_compl_iff,not_not] using hmem
    obtain ⟨y,hy,heq⟩ := hout
    change t < ‖y‖ at hy
    have hr : r < ‖y‖ := (le_max_right e.radius r).trans_lt hy
    have htail : c.chart.symm x ∈ e.outerTail r := ⟨y,hr,heq⟩
    exact (hend c x hx htail hg).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hpos _).le)

private theorem uniform_margins_algebra (A B N Q U : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hU : 0 ≤ U) :
    ∃ k > (0:ℝ), ∀ (p P₀ P₁ ρ K f Ric : ℝ), 0 ≤ p → 0 < P₀ → 0 < P₁ →
      ρ ≤ A*P₀ → K ≤ B*P₀ → f^2 ≤ Q*P₁ → |Ric| ≤ U*P₁ →
      ρ+(27+2*p)*K+6*(N*P₀) < (k*(1+p))*P₀ ∧
      p*f^2/8-Ric ≤ (k*(1+p))*P₁ := by
  let k := max (A+29*B+6*N+1) (Q/8+U+1)
  have hleft : A+29*B+6*N+1 ≤ k := le_max_left ..
  have hright : Q/8+U+1 ≤ k := le_max_right ..
  have hk : 0 < k := by linarith only [hA,hB,hN,hleft]
  refine ⟨k,hk,?_⟩
  intro p P₀ P₁ ρ K f Ric hp h₀ h₁ hρ hK hf hRic
  have hpk := mul_le_mul_of_nonneg_right hleft hp
  have hpkr := mul_le_mul_of_nonneg_right hright hp
  have hcoeff : A+(27+2*p)*B+6*N < k*(1+p) := by
    nlinarith only [hleft,hpk,hB,mul_nonneg hp hB,mul_nonneg hp hN,mul_nonneg hp hA,hp]
  have hcoeff' : p*Q/8+U ≤ k*(1+p) := by
    nlinarith only [hright,hpkr,hQ,mul_nonneg hp hU,hp]
  constructor
  · apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hcoeff h₀)
    have hKb := mul_le_mul_of_nonneg_left hK (by linarith only [hp] : 0 ≤ 27+2*p)
    linarith only [hρ,hKb]
  · apply le_trans _ (mul_le_mul_of_nonneg_right hcoeff' h₁.le)
    have hRic' := (neg_le_abs Ric).trans hRic
    have hfb := mul_le_mul_of_nonneg_left hf hp
    linarith only [hfb,hRic']


/-- A data-only linear penalty prefactor and one truncation threshold
control both forcing margins for every classical first-trace representative.
The derivative bound is for the actual scaled tensor in the selected chart.
No gradient maximum or slope alignment hypothesis enters these estimates. -/
theorem exists_uniform_normal_interior_penalty (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty)
    (S : Set M) (hS : IsCompact S) (hK : ∀ z ∉ S, data.secondFundamentalForm z = 0)
    (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) (ρ P₀ P₁ : M → ℝ)
    (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (h₀ : ∀ z, 0 < P₀ z) (h₁ : ∀ z, 0 < P₁ z)
    (hρ : ∃ A ≥ (0:ℝ), ∀ z, ρ z ≤ A*P₀ z)
    (hweight : ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      L*‖y‖^(-2*β) ≤ P₁ (e.chart.symm y)) :
    ∃ R₀ > (0:ℝ), ∃ k > (0:ℝ), ∃ n ≥ (0:ℝ), ∀ R : ℝ, R₀ ≤ R →
      let D := (e.outerTail R)ᶜ
      ∀ (scale τ a b p : ℝ) (hs : 0 < scale), 0 < τ → |a| ≤ 1 → |b| ≤ 1 → 0 ≤ p →
      ∀ F Z : M → ℝ, ContinuousOn F D →
      (∀ z ∈ D, z ∉ interior D ∩ (𝓡∂ 3).interior M → F z = 0) →
      SolvesFirstTrace D data F Z a scale τ hs →
      ∀ c : SmoothCoordinateChart M, ∀ x ∈ c.chart.target, c.chart.symm x ∈ D →
      c.metricInCoordinates data x = 1 → fderiv ℝ (c.metricInCoordinates data) x = 0 →
      let z := c.chart.symm x
      let N := n*P₀ z
      let size := k*(1+p)
      (∀ i j l : SpatialIndex, |partialDerivative i (fun y => (b • c.tensorInCoordinates data y) j l) x| ≤ N) ∧
      ρ z+(27+2*p)*tensorNormSq 1 (b • c.tensorInCoordinates data x)+6*N < size*P₀ z ∧
      p*(τ*F z)^2/8-coordinateRicci (c.metricInCoordinates data) x 0 0 ≤ size*P₁ z := by
  obtain ⟨A,hA,hsource⟩ := hρ
  obtain ⟨B,hB,n,hn,htensor⟩ := exists_weighted_compact_tensor_bounds data S hS hK P₀ hP₀ h₀
  obtain ⟨R₀,hR₀,Q,hQ,hforcing⟩ :=
    exists_weighted_capillary_forcing e data hdecay hcore S hS hK β hβ hβ₁ P₁ hP₁ h₁ hweight
  obtain ⟨r,_,E,hE,htail⟩ := eventually_normalized_ricci_penalty e data hdecay β hβ hβ₁ P₁ hweight
  obtain ⟨U,hU,hRic⟩ := global_normal_ricci_of_end e data hdecay hcore P₁ hP₁ h₁ r E hE htail
  obtain ⟨k,hk,hmargins⟩ := uniform_margins_algebra A B n Q U hA hB hn hQ hU
  refine ⟨R₀,hR₀,k,hk,n,hn,?_⟩
  intro R hR D scale τ a b p hs hτ ha hb hp F Z hc hd heq c x hx hz hg hnorm z N size
  obtain ⟨hK',hpartials⟩ := htensor c x hx hg hnorm b hb
  exact ⟨hpartials,hmargins p (P₀ z) (P₁ z) (ρ z) _ (τ*F z) _ hp (h₀ _) (h₁ _)
    (hsource z) hK' (hforcing R hR scale τ a hs hτ ha F Z hc hd heq _ hz) (hRic c x hx hg hnorm)⟩

end JSPPenrose.FixedProfileJet
