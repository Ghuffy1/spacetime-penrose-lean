import JSPPenrose.EndCutCoordinates
import JSPPenrose.EndShellBarrier

/-! Linear growth from zero on both moving outer spheres, with an exponentially decreasing coefficient. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open EndBarrier Elliptic

theorem end_shell (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ shell u.r,
        |u.zeroFirst (e.chart.symm x)| ≤ (C * Real.exp (-(d*u.r))) * (u.r - ‖x‖) := by
  obtain ⟨B,hB,d,hd,r,hr,L,bd⟩ := P.cut_decay e he
  obtain ⟨r₀,hr₀,conv⟩ := P.convex_radius e he
  obtain ⟨r₁,_,ext⟩ := P.exterior_region e he
  let b₀ := max (max r r₀) r₁
  refine ⟨2*B*Real.exp d,by positivity,d,hd,max L (b₀+2),?_⟩
  intro u hu
  have hl : L ≤ u.r := (le_max_left _ _).trans hu
  have gap : b₀ < u.r - 1 := by linarith only [(le_max_right _ _).trans hu]
  have far (y : SpatialPoint) (hy : y ∈ shell u.r) : b₀ < ‖y‖ := gap.trans_le hy.1
  have hbr : r ≤ b₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hbr₀ : r₀ ≤ b₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hbr₁ : r₁ ≤ b₀ := le_max_right _ _
  have hR : 1 ≤ u.r := by linarith only [hr,hbr,gap]
  have hgeo y (hy : y ∈ shell u.r) := ext y (hbr₁.trans_lt (far y hy))
  let f := u.zeroFirst ∘ e.chart.symm
  let M₀ := B * Real.exp (-(d*(u.r-1)))
  have hm : 0 ≤ M₀ := by unfold M₀; positivity
  have ct : ContinuousOn f (shell u.r) := u.continuous_zeroFirst.comp_continuousOn
    (e.chart.continuousOn_symm.mono fun _ hy => (hgeo _ hy).1)
  have hi (y : SpatialPoint) (hy : y ∈ shell u.r) (hy' : ‖y‖=u.r-1) : |f y| ≤ M₀ := by
    simpa only [f,Function.comp_apply,hy',M₀] using bd u hl y (hbr.trans_lt (far y hy))
  have ho (y : SpatialPoint) (hy : y ∈ shell u.r) (hy' : ‖y‖=u.r) : f y = 0 :=
    u.end_vanish e he (one_pos.trans_le hR) (hgeo _ hy).1 hy'.ge
  let g := e.metricInCoordinates data
  let j := chartFirstJet e data u.F u.Z
  let S := fun y => tracePrincipal (g y)⁻¹ P.n P.positive (j y)
  let A := fun y => matrixCLM (S y)
  let b := connectionDrift g S
  let c := fun y => P.τ / FixedProfileJet.fluxWeight (g y)⁻¹ P.n P.positive (j y)
  have solve (z : SpatialPoint) (hz : z ∈ shell u.r) (hn : f z ≠ 0) :
      GoodAt A c z ∧ ContDiffAt ℝ 2 f z ∧ nondivOperator A b c f z = 0 ∧
      nondivOperator A b c quadraticRadius z ≤ c z * quadraticRadius z := by
    obtain ⟨ht,zero,hI,hD⟩ := hgeo z hz
    obtain ⟨hf,hh,eq⟩ := u.zeroFirst_trace e ht zero hn
    have pos := e.metricInCoordinates_posDef data ht
    obtain ⟨hg,_,reg,op⟩ := homogeneous_at g P.n P.τ P.positive P.hτ f j
      ((e.metricInCoordinates_contDiffAt data ht).differentiableAt (by simp)) pos hI hD hf hh eq
    refine ⟨hg,reg,op,?_⟩
    have sr : (S z).PosSemidef := (tracePrincipal_posDef _ pos.inv _ _ _).posSemidef
    have hh' := (conv z (hbr₀.trans_lt (far z hz))).2.2 (S z) sr
    unfold A b
    rw [end_operator_eq_contraction g S c quadraticRadius z
      (quadraticRadius_contDiff.contDiffAt.of_le (by norm_num))]
    exact add_le_of_nonpos_left (neg_nonpos.mpr hh')
  intro x hx
  have eq : 2*B*Real.exp d * Real.exp (-(d*u.r)) = 2*M₀ := by
    rw [mul_assoc,← Real.exp_add,show d + -(d*u.r) = -(d*(u.r-1)) by ring]
    exact mul_assoc _ _ _
  rw [eq]
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    refine shell_comparison A b c hR hm (f:=fun y => -f y) ct.neg
      (fun _ hy hh => (neg_le_abs _).trans (hi _ hy hh)) (fun _ hy hh => neg_eq_zero.mpr (ho _ hy hh))
      ?_ x hx
    intro z hz _ _ hn
    obtain ⟨pos,reg,op,hq⟩ := solve z hz (neg_ne_zero.mp hn)
    exact ⟨pos,reg.neg,by rw [nondivOperator_neg A b c reg,op,neg_zero],hq⟩
  exact shell_comparison A b c hR hm ct (fun _ hy hh => (le_abs_self _).trans (hi _ hy hh)) ho
    (fun z hz _ _ => solve z hz) x hx

end JSPPenrose.FixedProfileJet.ExhaustionData
