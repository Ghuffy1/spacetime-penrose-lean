import PhysicalPowerBalance
import ProfileEstimates.UniformInteriorPenalty

/-! Local power energy with the physical graph denominator and Riemannian norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Manifold Matrix SmoothCoordinateChart ClosedFloorEstimates CoupledWarp ManifoldMixedGraph
open scoped ContDiff Manifold Topology

private theorem root_power_coercivity (n δ τ ε size P N : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ)
    (hP : 0≤P) (penalty : ℝ → ℝ) (hp : ∀ v, penalty v≤1) :
    ∃ a>(0:ℝ), ∃ C>(0:ℝ), ∀ (K : CovariantTensor) (j : Input) (s k η : ℝ) (dη : CartesianPoint)
      (ρ P₀ P₁ : ℝ), s∈Icc (0:ℝ) 3 → 1≤k → 5*(n+2)^2≤k*δ →
      (∀ i≠(0:SpatialIndex), j.2.2.1 i=0) → (∀ i l, K i l=K l i) →
      (∀ i l, j.2.2.2 i l=j.2.2.2 l i) → 0≤ρ → tensorNormSq 1 K≤N →
      size*(P₀+(1-(denominator 1 n hn j)⁻¹)*P₁)∈Icc 0 P →
      let D := denominator 1 n hn j
      let X := Real.sqrt D
      let E := Real.exp (2*k*j.1)*X
      a*(E*η^2*(X+k*D⁻¹*axialPair 1 j.2.1 j.2.1)) ≤
        powerTestWork n hn j K s k η dη δ τ ε size ρ P₀ P₁ penalty+
        C*(E*(axialPair 1 dη dη+k*η^2)) := by
  let c := δ*τ/Real.exp 1
  let b := 4/(4+n)
  let a := min c b
  let C := max 17 (3*N+P+c)
  have hc : 0<c := div_pos (mul_pos hδ hτ) (Real.exp_pos _)
  have hb : 0<b := div_pos (by norm_num) (by linarith)
  have ha : 0<a := lt_min hc hb
  have hC : 0<C := lt_of_lt_of_le (by norm_num : (0:ℝ)<17) (le_max_left _ _)
  refine ⟨a,ha,C,hC,?_⟩
  intro K j s k η dη ρ P₀ P₁ path hk large axis symK symH ρpos bound charge D X E
  let p := profileSlope n (height 1 n hn j)
  let χ := axialWeight p D⁻¹
  have positive := (denominator_pos 1 n hn j)
  have d₁ : 1≤D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have di := inv_pos.mpr positive
  have di₁ : D⁻¹≤1 := (inv_le_one₀ positive).mpr d₁
  have range : 0≤p ∧ p≤n := profileSlope_bounds hn.le _
  have rb := axialDenominator_pos range.1 di₁
  have upper : 4+p*(1-D⁻¹)≤4+n := by linarith only [range.2,mul_nonneg range.1 di.le]
  have axial : a*D⁻¹≤χ := by
    apply (mul_le_mul_of_nonneg_right (min_le_right c b) di.le).trans
    change (4/(4+n))*D⁻¹≤4*D⁻¹/(4+p*(1-D⁻¹))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) di.le) rb upper
  have per : a*D⁻¹≤1 := (mul_le_mul_of_nonneg_left di₁ ha.le).trans (by
    rw [mul_one]
    exact (min_le_right c b).trans ((div_le_one (by linarith : 0<4+n)).mpr (by linarith)))
  have coercive (v : CartesianPoint) : a*D⁻¹*axialPair 1 v v≤axialPair χ v v := by
    dsimp only [axialPair]
    nlinarith only [mul_le_mul_of_nonneg_right axial (sq_nonneg (v 0)),
      mul_le_mul_of_nonneg_right per (sq_nonneg (v 1)),mul_le_mul_of_nonneg_right per (sq_nonneg (v 2))]
  have nz (v : CartesianPoint) : 0≤axialPair 1 v v := by
    dsimp only [axialPair]
    nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  have χnz : 0≤axialPair χ j.2.1 j.2.1 := (mul_nonneg (mul_nonneg ha.le di.le) (nz _)).trans (coercive _)
  have Q : 0≤quadratic 1 K n hn j := by
    apply le_trans _ (orthonormal_axial_quadratic_controls_height K n hn j axis symK symH)
    positivity
  have hx : 0≤X := Real.sqrt_nonneg _
  have he : 0≤E := mul_nonneg (Real.exp_pos _).le hx
  have hk₀ := zero_le_one.trans hk
  have first : a*(X+k*D⁻¹*axialPair 1 j.2.1 j.2.1)≤
      δ/2*quadratic 1 K n hn j+c*X+2*k*axialPair χ j.2.1 j.2.1 := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left c b) hx,
      mul_le_mul_of_nonneg_left (coercive j.2.1) hk₀,mul_nonneg hk₀ χnz,mul_nonneg (div_nonneg hδ.le (by norm_num : (0:ℝ)≤2)) Q]
  have tensor : 3*k*tensorNormSq 1 K+P+c ≤ C*k := by
    linarith only [mul_le_mul_of_nonneg_left bound (by positivity : 0≤3*k),
      mul_le_mul_of_nonneg_right hk (add_nonneg hP hc.le),mul_le_mul_of_nonneg_right (le_max_right 17 (3*N+P+c)) hk₀]
  have last : 17*axialPair 1 dη dη+η^2*(3*k*tensorNormSq 1 K+P+c) ≤ C*(axialPair 1 dη dη+k*η^2) := by
    linarith only [mul_le_mul_of_nonneg_right (le_max_left 17 (3*N+P+c)) (nz dη),
      mul_le_mul_of_nonneg_left tensor (sq_nonneg η)]
  have work := canonical_root_power_work n δ τ ε size P hn hδ hτ K j s k η dη path hk large axis symK symH ρ P₀ P₁ ρpos penalty hp charge
  change E*η^2*(δ/2*quadratic 1 K n hn j+c*X+2*k*axialPair χ j.2.1 j.2.1) ≤
    powerTestWork n hn j K s k η dη δ τ ε size ρ P₀ P₁ penalty+E*(17*axialPair 1 dη dη+η^2*(3*k*tensorNormSq 1 K+P+c)) at work
  linarith only [work,mul_le_mul_of_nonneg_left first (mul_nonneg he (sq_nonneg η)),mul_le_mul_of_nonneg_left last he]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def intrinsicPowerEnergy (data : SmoothInitialData M) (p : OriginalProfileInput M) (k : ℝ) (η : M → ℝ) (q : M) : ℝ :=
  let D := IntrinsicFixedProfileSecondMap.denominator data p.prescribed p.function p.scale p.hscale q
  let X := Real.sqrt D
  (Real.exp (2*k*p.prescribed q)*X)*(η q)^2*(X+k*D⁻¹*(data.tangentNorm q (data.gradient p.prescribed q))^2)

def intrinsicPowerError (data : SmoothInitialData M) (p : OriginalProfileInput M) (k : ℝ) (η : M → ℝ) (q : M) : ℝ :=
  let D := IntrinsicFixedProfileSecondMap.denominator data p.prescribed p.function p.scale p.hscale q
  (Real.exp (2*k*p.prescribed q)*Real.sqrt D)*((data.tangentNorm q (data.gradient η q))^2+k*(η q)^2)

omit [T2Space M] in
private theorem normal_gradient_sq (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (V : M → ℝ) (x : SpatialPoint) (hx : x∈c.chart.target) (hg : c.metricInCoordinates data x=1)
    (hv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V (c.chart.symm x)) :
    let v := fun i => partialDerivative i (V ∘ c.chart.symm) x
    axialPair 1 v v=(data.tangentNorm (c.chart.symm x) (data.gradient V (c.chart.symm x)))^2 := by
  intro v
  have sq := (chart_slope_eq_coordinate_jet c data (V ∘ c.chart.symm) (V ∘ c.chart.symm) x hx).symm.trans
    (c.profileSlopeSquareInChart_eq_tangentNorm_sq data V hx hv)
  simp only [hg,inv_one,slopeNormSq,joinChartJet,Matrix.one_mulVec] at sq
  change max 0 (v ⬝ᵥ v)=_ at sq
  have ne : 0≤v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [max_eq_right ne] at sq
  rw [←sq]
  simp [axialPair,dotProduct,Fin.sum_univ_three]

set_option maxHeartbeats 600000 in
/-- The lower energy controls the squared physical gradient divided by
the graph root, as well as the squared graph root. The constants precede
the solution, the test, the point and the active homotopy parameter. -/
theorem physical_pointwise_power_energy (data : SmoothInitialData M) (core : Set M) (hc : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0) (n δ τ ε size : ℝ)
    (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hzs : 0≤size) (penalty : ℝ → ℝ) (hp : ∀ v, penalty v≤1) :
    ∃ a>(0:ℝ), ∃ C>(0:ℝ), ∀ (s k : ℝ), s∈Icc (0:ℝ) 3 → 1≤k → 5*(n+2)^2≤k*δ →
    ∀ (F Z ρ P₀ P₁ η : M → ℝ) (q : M), (𝓡∂ 3).IsInteriorPoint q →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F q → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z q → MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) η q →
      0≤ρ q → P₀ q∈Icc (0:ℝ) 1 → P₁ q∈Icc (0:ℝ) 1 →
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      a*intrinsicPowerEnergy data p k η q ≤ physicalPowerWork data p k η q+C*intrinsicPowerError data p k η q := by
  obtain ⟨N,_,_,_,tensor⟩ := exists_weighted_compact_tensor_bounds data core hc support (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  obtain ⟨a,ha,C,hC,comparison⟩ := root_power_coercivity n δ τ ε size (2*size) N hn hδ hτ (by positivity) penalty hp
  refine ⟨a,ha,C,hC,?_⟩
  intro s k path hk large F Z ρ P₀ P₁ η q inside f z hv source h₀ h₁ p
  obtain ⟨c,_,target,back,_,_,metric,normal,axis⟩ := exists_slope_aligned_normal_chart data F q inside (f.mdifferentiableAt (by norm_num))
  let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) 0
  let K := c.tensorInCoordinates data 0
  let v := fun i => partialDerivative i (η ∘ c.chart.symm) 0
  have hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm 0) := back ▸ f
  have hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm 0) := back ▸ z
  have hη : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) η (c.chart.symm 0) := back ▸ hv
  have eqWork : physicalPowerWork data p k η q=powerTestWork n hn j K s k (η q) v δ τ ε size (ρ q) (P₀ q) (P₁ q) penalty := by
    have e := physical_power_in_normal_chart c data p k η 0 target metric hf hz hη
    change physicalPowerWork data p k η (c.chart.symm 0)=powerTestWork n hn j K s k (η (c.chart.symm 0)) v δ τ ε size
      (ρ (c.chart.symm 0)) (P₀ (c.chart.symm 0)) (P₁ (c.chart.symm 0)) penalty at e
    rwa [back] at e
  have az : axialPair 1 j.2.1 j.2.1=(data.tangentNorm q (data.gradient Z q))^2 := by
    have e := normal_gradient_sq c data Z 0 target metric (hz.mdifferentiableAt (by norm_num))
    change axialPair 1 j.2.1 j.2.1=_ at e
    rwa [back] at e
  have av : axialPair 1 v v=(data.tangentNorm q (data.gradient η q))^2 := by
    have e := normal_gradient_sq c data η 0 target metric hη
    change axialPair 1 v v=_ at e
    rwa [back] at e
  have val : j.1=Z q := congrArg Z back
  have de : denominator 1 n hn j=IntrinsicFixedProfileSecondMap.denominator data Z F n hn q := by
    have sq := (chart_slope_eq_coordinate_jet c data (F ∘ c.chart.symm) (Z ∘ c.chart.symm) 0 target).symm.trans
      ((c.profileSlopeSquareInChart_eq_tangentNorm_sq data F target (hf.mdifferentiableAt (by norm_num))).trans (data.tangentNorm_sq _ _))
    rw [metric,inv_one] at sq
    change slopeNormSq 1 j=IntrinsicFixedProfileSecondMap.slopeNormSq data F (c.chart.symm 0) at sq
    rw [back] at sq
    unfold denominator height IntrinsicFixedProfileSecondMap.denominator IntrinsicFixedProfileSecondMap.height
    rw [sq,val]
  have ax (i : SpatialIndex) (hi : i≠0) : j.2.2.1 i=0 := axis i hi
  have sym (i l : SpatialIndex) : K i l=K l i := c.tensorInCoordinates_symmetric data 0 i l
  have sh (i l : SpatialIndex) : j.2.2.2 i l=j.2.2.2 l i := chart_jet_hessian_symmetric c data _ _ 0
    (hf.comp 0 ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds target)).of_le (by norm_num))).contDiffAt i l
  have kbound : tensorNormSq 1 K≤N := by simpa only [one_smul,mul_one] using (tensor c 0 target metric normal 1 (by norm_num)).1
  clear_value j K v
  have one : 1≤denominator 1 n hn j := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have frac : (1-(denominator 1 n hn j)⁻¹)∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ one),sub_le_self _ (inv_pos.mpr (denominator_pos _ _ _ _)).le⟩
  have charge : size*(P₀ q+(1-(denominator 1 n hn j)⁻¹)*P₁ q)∈Icc (0:ℝ) (2*size) := by
    refine ⟨mul_nonneg hzs (add_nonneg h₀.1 (mul_nonneg frac.1 h₁.1)),?_⟩
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₀.2 (mul_le_mul frac.2 h₁.2 h₁.1 zero_le_one)) hzs]
  have estimate := comparison K j s k (η q) v (ρ q) (P₀ q) (P₁ q) path hk large ax sym sh source kbound charge
  dsimp only at estimate
  rw [←eqWork,az,av,de,val] at estimate
  exact estimate

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_pointwise_power_energy
