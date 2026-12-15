import FullPathGradient

/-! Bounds for both physical fields, including their one-sided derivatives on
the outer faces, at the approximation parameters used for continuation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Manifold OuterAtlas ManifoldMixedGraph FixedAxisFreezing CoupledWarp
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem slope_of_physical_height (n ε G z v : ℝ) (hn : 0<n) (hv : 0≤v) (high : z≤G)
    (lo : -ε≤profileHeight n hn (z,v)) : v≤Real.exp (4*(G+ε))/profileLapse n (-ε) := by
  let t := profileHeight n hn (z,v)
  let l := profileLapse n t
  have pos : 0<l := profileLapse_pos _ _
  have eqn := profileHeight_equation n hn (z,v)
  change t+Real.log (1+l^2*‖v‖^2)/8=z at eqn
  rw [Real.norm_eq_abs,abs_of_nonneg hv] at eqn
  have den : 1+l^2*v^2=Real.exp (8*(z-t)) :=
    (Real.exp_log (show 0<1+l^2*v^2 by positivity)).symm.trans (congrArg Real.exp (by linarith only [eqn]))
  have sq : (l*v)^2≤(Real.exp (4*(G+ε)))^2 := calc
    _ ≤ 1+l^2*v^2 := by rw [mul_pow]; linarith
    _ = _ := den
    _ ≤ Real.exp (4*(G+ε)+4*(G+ε)) := Real.exp_le_exp.mpr (by change -ε≤t at lo; linarith)
    _ = _ := by rw [Real.exp_add,pow_two]
  have bound := (sq_le_sq₀ (mul_nonneg pos.le hv) (Real.exp_pos _).le).mp sq
  apply (le_div_iff₀ (profileLapse_pos _ _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (profileLapse_monotone hn.le lo) hv).trans bound

/-- On each fixed cut the strict height and one constant control both original
fields and both within-gradients for every regular solution on the closed path. -/
theorem two_end_full_path_pair [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    let P₁ := twoEndWeight c b base (2*β)
    ∃ κ∈Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C>(0:ℝ),
      ∀ (n ε : ℝ) (hn : 0<n), 0<ε → ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      (∀ t, penalty t∈Icc (0:ℝ) 1) → (∀ t, 1≤t → penalty t=0) →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ r>(0:ℝ), ∀ R≥r, ∀ T≥r,
      let D := twoEndTruncation c b R T
      ∀ δ∈Ioc (0:ℝ) (1/8), ∃ G≥(0:ℝ), ∀ s∈Icc (0:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε (C*(1+n)^2) hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q) → ∀ q∈D, lower≤H q ∧ |F q|≤G ∧ |Z q|≤G ∧
        data.tangentNorm q (data.gradientWithin D F q)≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro base P₀ P₁
  obtain ⟨κ,hκ,source,C,hC,prepared⟩ := two_end_full_path_gradient c b data r₁ r₂ rate β geom hβ hβ₁ margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp atZero pr off
  obtain ⟨lower,hl,estimate⟩ := prepared n ε hn hε penalty hp atZero pr off
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,cuts⟩ := estimate τ hτ
  refine ⟨r,hr,?_⟩
  intro R hR T hT D δ hδ
  obtain ⟨G,hG,allFields⟩ := cuts R hR T hT δ hδ
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  have trace : Continuous (data.intrinsicTrace data.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ => (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt
  obtain ⟨A,hA⟩ := compact.exists_bound_of_continuousOn trace.continuousOn
  let cap := max 0 A
  let slope := Real.exp (4*(G+ε))/profileLapse n (-ε)
  let B := max (cap/τ) (max slope G)
  have gz : G≤B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hG.trans gz,?_⟩
  intro s path F Z p sol H floor q hq
  obtain ⟨height,val,grad⟩ := allFields s path F Z sol floor q hq
  have first := solves_first_trace_of_intrinsic_equation D (ProfileHomotopy.dataAt data s) F Z 1 n τ hn
    sol.first_regular sol.first_equation
  have traceEq := first_trace_on_tensor_path D data F Z s 1 n τ hn first
  have capillary := classical_capillary_bound D data F Z (1*ProfileHomotopy.tensorFactor s) n τ cap hn hτ (le_max_left _ _)
    (fun q hq => (hA q hq).trans (le_max_right _ _)) compact sol.first_regular.continuousOn
    (fun y hy out => (sol.zero y ⟨hy,fun hi => out ⟨hi,geom.interior y⟩⟩).1) traceEq q hq
  rw [one_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg _),abs_mul,abs_of_pos hτ] at capillary
  have cf : |F q|≤cap/τ := (le_div_iff₀ hτ).mpr (by
    rw [mul_comm]
    exact capillary.trans ((mul_le_mul_of_nonneg_right (ProfileHomotopy.tensorFactor_le_one _) (le_max_left _ _)).trans_eq (one_mul _)))
  have df := slope_of_physical_height n ε G (Z q) (data.tangentNorm q (data.gradientWithin D F q)) hn
    (data.tangentNorm_nonneg _ _) ((le_abs_self _).trans val) (floor q hq)
  exact ⟨height,cf.trans (le_max_left _ _),val.trans gz,df.trans ((le_max_left _ _).trans (le_max_right _ _)),grad.trans gz⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_full_path_pair
