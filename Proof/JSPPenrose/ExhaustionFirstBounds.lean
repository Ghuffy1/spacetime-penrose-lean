import JSPPenrose.ExhaustionFamily

/-! One common capillary bound and first-field slope estimate on all sufficiently large closed cuts. -/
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

theorem first_trace (u : P.Solution) :
    SolvesFirstTrace (P.cut u.r) data u.F u.Z 1 P.n P.τ P.positive :=
  solves_first_trace_of_intrinsic_equation _ _ _ _ _ _ _ _ u.equations.first_regular
    u.equations.first_equation

theorem cap_bound :
    ∃ C ≥ (0:ℝ), ∀ u : P.Solution, ∀ x ∈ P.cut u.r, |P.τ*u.F x| ≤ C := by
  obtain ⟨C,hC,bd⟩ := global_trace_bound data P.geom.tensor_support
  refine ⟨C,hC,?_⟩
  intro u x hx
  have h := classical_capillary_bound (P.cut u.r) data u.F u.Z 1 P.n P.τ C P.positive P.hτ hC
    (fun q _ => bd q) (P.cut_compact _) u.equations.first_regular.continuousOn
    (fun q hq hn => (u.equations.zero q ⟨hq,fun hi => hn ⟨hi,P.geom.interior q⟩⟩).1)
    (P.first_trace u) x hx
  rwa [abs_one,one_mul] at h

theorem slope_from_value (u : P.Solution) (x : M) (hx : x ∈ P.cut u.r)
    (B : ℝ) (h : u.Z x ≤ B) :
    data.tangentNorm x (data.gradientWithin (P.cut u.r) u.F x) ≤
      Real.exp (4*(B+P.ε)) / profileLapse P.n (-P.ε) := by
  let v := data.tangentNorm x (data.gradientWithin (P.cut u.r) u.F x)
  let t := profileHeight P.n P.positive (u.Z x,v)
  let l := profileLapse P.n t
  have hv : 0 ≤ v := data.tangentNorm_nonneg _ _
  have lo : -P.ε ≤ t := u.floor x hx
  have hl : 0 < l := profileLapse_pos _ _
  have eq := profileHeight_equation P.n P.positive (u.Z x,v)
  change t + Real.log (1+l^2*‖v‖^2)/8 = u.Z x at eq
  rw [Real.norm_eq_abs,abs_of_nonneg hv] at eq
  have den : 1+l^2*v^2 = Real.exp (8*(u.Z x-t)) :=
    (Real.exp_log (show 0 < 1+l^2*v^2 by positivity)).symm.trans
      (congrArg Real.exp (by linarith only [eq]))
  have sq : (l*v)^2 ≤ (Real.exp (4*(B+P.ε)))^2 := calc
    _ ≤ 1+l^2*v^2 := by rw [mul_pow]; linarith
    _ = _ := den
    _ ≤ Real.exp (4*(B+P.ε)+4*(B+P.ε)) := Real.exp_le_exp.mpr (by linarith only [h,lo])
    _ = _ := by rw [Real.exp_add,pow_two]
  have bound := (sq_le_sq₀ (mul_nonneg hl.le hv) (Real.exp_pos _).le).mp sq
  apply (le_div_iff₀ (profileLapse_pos _ _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (profileLapse_monotone P.positive.le lo) hv).trans bound

theorem global_bounds :
    ∃ C > (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ P.cut u.r,
      |u.F x| ≤ C ∧ |u.Z x| ≤ C ∧
      data.tangentNorm x (data.gradientWithin (P.cut u.r) u.F x) ≤ C := by
  obtain ⟨B,hB,L,high⟩ := P.ceiling
  obtain ⟨D,hD,cap⟩ := P.cap_bound
  let E := Real.exp (4*(B+P.ε)) / profileLapse P.n (-P.ε)
  let C := max (max B P.ε) (max E (D/P.τ))
  have h₁ : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : P.ε ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,hB.trans_le h₁,L,?_⟩
  intro u hu x hx
  have hz := high u hu x hx
  have lower := (u.floor x hx).trans (physical_height_le_value P.n P.positive (u.Z x)
    (data.tangentNorm x (truncationGradient data (P.cut u.r) u.F x)))
  refine ⟨?_,abs_le.mpr ⟨(neg_le_neg h₂).trans lower,hz.trans h₁⟩,
    (P.slope_from_value u x hx B hz).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  apply (le_div_iff₀ P.hτ).mpr
  have t := cap u x hx
  rwa [abs_mul,abs_of_pos P.hτ,mul_comm] at t

end JSPPenrose.FixedProfileJet.ExhaustionData
