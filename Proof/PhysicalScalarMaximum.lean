import ScalarMaximumComparison
import SecondFluxState
import TwoEndVariationalBalance

/-! The scalar ceiling follows from the original local equation wherever
the physical tensor drift vanishes near a candidate maximum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter MeasureTheory Metric Manifold SmoothCoordinateChart CoupledWarp ManifoldMixedGraph ClosedFloorEstimates
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem physical_bulk_at_drift_free_max (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (n s δ τ ε size : ℝ) (hn : 0<n) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target)
    (f z ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 z U) (hρ : ContinuousOn ρ U)
    (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty)
    (x : SpatialPoint) (hx : x∈U) (hg : c.metricInCoordinates data x=1)
    (axis : ∀ i≠(0:SpatialIndex), partialDerivative i f x=0)
    (maximum : ∀ y∈U, z y≤z x) (nodrift : ∀ y∈U, 1≤s ∨ c.tensorInCoordinates data y=0)
    (eqn : ∀ r : ℝ, closedBall x r⊆U →
      CanonicalWeakBalanceOn c data n s δ τ ε size hn (ball x r) f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty) :
    canonicalCoordinateBulk c data n s δ τ ε size hn f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty x ≤ 0 := by
  let P := secondFluxStateMaps c data n hn ∘ fieldFluxState f z
  let A : TensorField := fun y => (P y).1
  have hP : ContDiffAt ℝ 1 P x :=
    (second_flux_state_smooth c data n hn (fieldFluxState f z x) (hu hx)).comp x
      (contDiffAt_id.prodMk ((hz.contDiffAt (ho.mem_nhds hx)).prodMk
        ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num))))
  have ha (i k : SpatialIndex) : ContDiffAt ℝ 1 (fun y => A y i k) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hP.fst i) k
  have entry (y : SpatialPoint) (i k : SpatialIndex) :
      A y i k=4*chartFluxWeight c data n hn z f y*chartHeightAxial c data n hn z f y i k :=
    (second_flux_state_matches c data n s hn f z y k).1 i
  let t := c.profileHeightInChart data n hn z f x
  let Q := c.profileSlopeSquareInChart data f x
  let R := normSquareResponse (profileLapse n) t Q
  have hR : 0<R := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hn.le)
    _ _ (c.profileSlopeSquareInChart_nonneg data f (hu hx))
  obtain ⟨lam,hl,hell⟩ := chart_height_principal_at_join c data n hn f z x (hu hx) hg axis
  have factor (i k : SpatialIndex) : A x i k=(4/R)*chartHeightPrincipal c data n hn z f x i k := by
    rw [entry]
    change 4*_ * _=4/R*(_*R*_)
    field_simp
  have hK : ContinuousOn (c.tensorInCoordinates data) U := fun y hy =>
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
      (chart_prepared_tensor_regular c data y (hu hy) i k).continuousAt).continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data n s δ τ ε size hn ho hu f z
    (c.tensorInCoordinates data) hf hz hK ρ P₀ P₁ penalty hρ h₀ h₁ hp
  apply source_nonpos_at_C1_max ho z _ A hz hS x hx maximum ha ((4/R)*lam) (by positivity)
  · intro v
    calc
      _ = (4/R)*(lam*∑ i, v i^2) := mul_assoc _ _ _
      _ ≤ (4/R)*(∑ i, ∑ k, chartHeightPrincipal c data n hn z f x i k*v i*v k) :=
        mul_le_mul_of_nonneg_left (hell v) (by positivity)
      _ = _ := by simp only [factor,Finset.mul_sum,mul_assoc]
  · intro r hr φ hφ hk ht
    have hw := eqn r hr φ hφ hk ht
    apply Eq.trans _ hw
    apply Finset.sum_congr rfl
    intro k _
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro y hy
    have inside := hr (ball_subset_closedBall hy)
    apply congrArg (·*partialDerivative k φ y)
    rw [canonical_coordinate_flux_eq c data n s hn f z (c.tensorInCoordinates data) y (hu inside) k]
    have zeroDrift : chartDriftFlux c data n s hn z f (c.tensorInCoordinates data) k y=0 := by
      rcases nodrift y inside with hs | hzero
      · simp [chartDriftFlux,chartDriftMatrix,max_eq_right (sub_nonpos.mpr hs)]
      · simp [chartDriftFlux,chartDriftMatrix,hzero]
    rw [zeroDrift,add_zero]
    simp only [chartScalarFlux,Finset.mul_sum,entry]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem high_bulk_positive (n δ τ ε size : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ)
    (hsize : 0≤size) (penalty : ℝ → ℝ) (hp : ∀ t, penalty t∈Icc (0:ℝ) 1)
    (off : ∀ t, 1≤t → penalty t=0) :
    ∃ B>(0:ℝ), ∀ (s ρ P₀ P₁ : ℝ) (K : CovariantTensor) (j : Input), s<4 →
      B≤j.1 → 0<ρ → P₀∈Icc (0:ℝ) 1 → P₁∈Icc (0:ℝ) 1 →
      (∀ i≠(0:SpatialIndex), j.2.2.1 i=0) → (∀ i k, K i k=K k i) →
      (∀ i k, j.2.2.2 i k=j.2.2.2 k i) → 0<scalarLoad 1 K n hn s δ τ ε size ρ P₀ P₁ penalty j := by
  obtain ⟨B,hB,he⟩ := exists_high_cutoff_for_scalarLoad n δ τ ε size (2*size) hn hδ hτ penalty hp off
  refine ⟨B,hB,?_⟩
  intro s ρ P₀ P₁ K j hs hz hρ h₀ h₁ ha hK hH
  let D := denominator 1 n hn j
  have hd : 1≤D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have frac : 0≤1-D⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hd)
  have bound : (1-D⁻¹)*P₁≤1 := (mul_le_mul_of_nonneg_left h₁.2 frac).trans
    (by simpa using sub_le_self (1:ℝ) (inv_nonneg.mpr (zero_le_one.trans hd)))
  have upper : size*(P₀+(1-D⁻¹)*P₁)≤2*size := by
    rw [mul_comm 2 size]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₀.2,bound]) hsize
  have low : 0≤size*(P₀+(1-D⁻¹)*P₁) := mul_nonneg hsize (add_nonneg h₀.1 (mul_nonneg frac h₁.1))
  have hu : 0<conformalWeight 1 n hn j := by
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
  have hquad : 0≤quadratic 1 K n hn j := by
    apply le_trans _ (orthonormal_axial_quadratic_controls_height K n hn j ha hK hH)
    have dinv : 0≤(denominator 1 n hn j)⁻¹ := (inv_pos.mpr (denominator_pos _ _ _ _)).le
    positivity
  have cap : 0≤profileCapillarySlope n (height 1 n hn j) (slopeNormSq 1 j) :=
    div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _)
  exact lt_of_lt_of_le (mul_pos (mul_pos (lt_min zero_lt_one (sub_pos.mpr hs)) hu)
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hδ.le hquad) hρ)
      (div_nonneg (mul_nonneg (mul_pos hδ hτ).le cap) (by norm_num))))
    (he 1 K j s ρ P₀ P₁ hs.le hz low upper)

set_option maxHeartbeats 500000 in
/-- On a compact Dirichlet truncation of the physical double, the original
weak equation controls the scalar throughout the cut. For an active drift,
only its tensor support needs a prior bound. For 1 ≤ s < 4 the equation
provides the entire bound. The constant precedes the radii and fields. -/
theorem variational_ceiling_from_tensor_support [T2Space M]
    (n δ τ ε size B : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hsize : 0≤size)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (hpr : ∀ t, penalty t∈Icc (0:ℝ) 1)
    (off : ∀ t, 1≤t → penalty t=0) :
    ∃ ceiling>(0:ℝ), ∀ (data : SmoothInitialData M) (D core : Set M),
      IsCompact D → D⊆(𝓡∂ 3).interior M → IsClosed core →
      (∀ q∉core, data.secondFundamentalForm q=0) →
      ∀ (ρ P₀ P₁ : M → ℝ), Continuous ρ → Continuous P₀ → Continuous P₁ →
      (∀ q∈D, 0<ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      ∀ s<4, ∀ F Z : M → ℝ,
      RegularVariationalCut data (reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty) D →
      (s<1 → ∀ q∈D∩core, Z q≤B) → ∀ q∈D, Z q≤ceiling := by
  obtain ⟨H,hH,positive⟩ := high_bulk_positive n δ τ ε size hn hδ hτ hsize penalty hpr off
  refine ⟨max H B,hH.trans_le (le_max_left _ _),?_⟩
  intro data D core compact hint closed outside ρ P₀ P₁ hρ h₀ h₁ rang s hs F Z sol hcore q hq
  obtain ⟨p,hpD,maxim⟩ := compact.exists_isMaxOn ⟨q,hq⟩ (show ContinuousOn Z D from sol.second_regular.continuousOn)
  apply (isMaxOn_iff.mp maxim q hq).trans
  by_contra! high
  have inside : p∈interior D := by
    by_contra h
    have he : Z p=0 := (sol.zero p ⟨hpD,h⟩).2
    exact (not_lt_of_ge (hH.trans_le (le_max_left H B)).le) (he ▸ high)
  let O : Set M := if 1≤s then univ else coreᶜ
  have ho : IsOpen O := by by_cases h : 1≤s <;> simp [O,h,closed.isOpen_compl]
  have pO : p∈O := by
    by_cases h : 1≤s
    · simp [O,h]
    · simp only [O,ite_eq_right h,mem_compl_iff]
      intro hc
      exact (not_lt_of_ge (hcore (lt_of_not_ge h) p ⟨hpD,hc⟩)) ((le_max_right H B).trans_lt high)
  have hF (y : M) (hy : y∈interior D) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F y :=
    (sol.first_regular y (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨c,hsrc,target,back,_,_,metric,_,axis⟩ :=
    exists_slope_aligned_normal_chart data F p (hint hpD) ((hF p inside).mdifferentiableAt (by norm_num))
  let U := c.chart.target ∩ c.chart.symm ⁻¹' (interior D ∩ O)
  have openU : IsOpen U := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target (isOpen_interior.inter ho)
  have targetU : U⊆c.chart.target := inter_subset_left
  have origin : (0:SpatialPoint)∈U := ⟨target,by
    change c.chart.symm 0∈interior D ∩ O
    rw [back]
    exact ⟨inside,pO⟩⟩
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  have fReg : ContDiffOn ℝ 2 f U := by
    intro y hy
    exact ((hF _ hy.2.1).comp y
      ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy.1)).of_le (by simp))).contDiffAt.contDiffWithinAt
  have zReg : ContDiffOn ℝ 1 z U := by
    intro y hy
    have he : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm y) :=
      (sol.second_regular _ (interior_subset hy.2.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy.2.1)
    exact (he.comp y ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy.1)).of_le (by simp))).contDiffAt.contDiffWithinAt
  have cont (a : M → ℝ) (ha : Continuous a) : ContinuousOn (a ∘ c.chart.symm) U :=
    ha.comp_continuousOn (c.chart.continuousOn_symm.mono targetU)
  have atMax (y : SpatialPoint) (hy : y∈U) : z y≤z 0 := by
    simpa only [z,Function.comp_apply,back] using isMaxOn_iff.mp maxim (c.chart.symm y) (interior_subset hy.2.1)
  have drift (y : SpatialPoint) (hy : y∈U) : 1≤s ∨ c.tensorInCoordinates data y=0 := by
    by_cases h : 1≤s
    · exact Or.inl h
    · right
      have out : c.chart.symm y∉core := by simpa [O,h] using hy.2.2
      ext i k
      change data.secondFundamentalForm (c.chart.symm y) _ _=0
      rw [outside _ out]
      rfl
  have nonpos := physical_bulk_at_drift_free_max c data n s δ τ ε size hn openU targetU f z
    (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty fReg zReg
    (cont ρ hρ) (cont P₀ h₀) (cont P₁ h₁) hp 0 origin metric axis atMax drift (by
      intro r hr
      have sub := ball_subset_closedBall.trans hr
      exact sol.interior_equation c hsrc (ball 0 r) isOpen_ball (sub.trans targetU)
        (fun y hy => ⟨(sub hy).2.1,hsrc (c.chart.map_target (sub hy).1)⟩))
  let j := joinChartJet (c.metricInCoordinates data) f z 0
  have val : j.1=Z p := congrArg Z back
  obtain ⟨source,w₀,w₁⟩ := rang p hpD
  have jHigh : H≤j.1 := by rw [val]; exact (le_max_left H B).trans high.le
  have sym (i k : SpatialIndex) : c.tensorInCoordinates data 0 i k=c.tensorInCoordinates data 0 k i :=
    c.tensorInCoordinates_symmetric data 0 i k
  have hHess : ∀ i k, j.2.2.2 i k=j.2.2.2 k i :=
    chart_jet_hessian_symmetric c data f z 0 (fReg.contDiffAt (openU.mem_nhds origin))
  have jAxis (i : SpatialIndex) (hi : i≠0) : j.2.2.1 i=0 := axis i hi
  simp only [canonicalCoordinateBulk,metric,inv_one,Function.comp_apply,back] at nonpos
  change c.volumeDensity data 0 * scalarLoad 1 (c.tensorInCoordinates data 0) n hn s δ τ ε size
    (ρ p) (P₀ p) (P₁ p) penalty j ≤ 0 at nonpos
  clear_value j
  exact (not_lt_of_ge nonpos) (mul_pos (c.volumeDensity_pos data target)
    (positive s (ρ p) (P₀ p) (P₁ p) (c.tensorInCoordinates data 0) j hs jHigh source w₀ w₁ jAxis sym hHess))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.variational_ceiling_from_tensor_support
