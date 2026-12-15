import JSPPenrose.BrayHalfBracket
import JSPPenrose.MetricDivergenceProduct

/-! A smooth superharmonic barrier from a regular defining function. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfUpperWallMeas : MeasurableSpace M := borel M
local instance BrayHalfUpperWallBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


theorem laplacian_comp (D : SmoothInitialData M) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    D.laplacian (φ ∘ f) x = deriv φ (f x) * D.laplacian f x +
      deriv (deriv φ) (f x) * speed D f x ^ 2 := by
  have he : D.gradient (φ ∘ f) = (deriv φ ∘ f) • D.gradient f :=
    funext (D.gradient_smooth_scalar_comp hφ hf)
  have hs : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  rw [← D.vectorDivergence_gradient,he,D.vectorDivergence_smul
    ((hs.contMDiff.comp hf).mdifferentiable (by simp) x)
    ((D.gradient_smooth hf.contMDiffAt).mdifferentiableAt (by simp)),D.vectorDivergence_gradient]
  exact congrArg (_ + ·) ((pairing_comp D f hf hs x).trans
    (congrArg (_ * ·) (pairing_self D f x)))

def boundaryBarrier (a y : ℝ) : ℝ := 2 * (Real.exp (-a*y) - 1)

theorem barrier_smooth (a : ℝ) : ContDiff ℝ ∞ (boundaryBarrier a) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).exp.sub contDiff_const)

theorem barrier_deriv (a : ℝ) :
    deriv (boundaryBarrier a) = fun y => 2 * (Real.exp (-a*y) * (-a)) := by
  ext y
  exact (((((hasDerivAt_id' y).const_mul (-a)).exp).sub_const 1).const_mul 2).deriv.trans
    (by simp)

theorem barrier_second (a y : ℝ) :
    deriv (deriv (boundaryBarrier a)) y = 2 * (Real.exp (-a*y) * (-a) * (-a)) := by
  rw [barrier_deriv]
  exact (((((hasDerivAt_id' y).const_mul (-a)).exp).mul_const (-a)).const_mul 2).deriv.trans
    (by simp)

theorem barrier_low (h : 1 ≤ a*t) : boundaryBarrier a t ≤ -1 := by
  have hm := Real.add_one_le_exp (a*t)
  have he : 2 ≤ Real.exp (a*t) := by linarith only [hm,h]
  rw [boundaryBarrier,neg_mul,Real.exp_neg]
  have hlt : (Real.exp (a*t))⁻¹ ≤ (2:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  linarith only [hlt]

theorem barrier_sign (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : 0 < a) (h : D.laplacian f p ≤ a * speed D f p ^ 2) :
    0 ≤ D.laplacian (boundaryBarrier a ∘ f) p := by
  rw [laplacian_comp D (barrier_smooth a) hf,barrier_second,barrier_deriv]
  exact (mul_nonneg (show 0 ≤ 2*a*Real.exp (-a*f p) by positivity)
    (sub_nonneg.mpr h)).trans_eq (by ring)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.nonneg (h : RegularDomain Ω W F) :
    ∀ x ∈ closure W, 0 ≤ F x := by
  have hs : closure W ⊆ {y | 0 ≤ F y} := by
    rw [h.region]
    exact closure_minimal (fun y hy => (show 0 < F y from hy).le)
      (isClosed_le continuous_const h.smooth.continuous)
  exact fun _ hx => hs hx

theorem RegularDomain.positive_sum (h : RegularDomain Ω W F) (D : SmoothInitialData M)
    (hk : IsCompact K) :
    ∃ m > (0:ℝ), ∀ x ∈ K ∩ closure W, m ≤ F x + speed D F x ^ 2 := by
  by_cases hn : (K ∩ closure W).Nonempty
  · have hc : Continuous (fun x => F x + speed D F x ^ 2) :=
      h.smooth.continuous.add ((D.defining_gradient_norm_continuous _ h.smooth).pow 2)
    obtain ⟨x,hx,hm⟩ := (hk.inter_right isClosed_closure).exists_isMinOn hn hc.continuousOn
    refine ⟨F x + speed D F x ^ 2,?_,fun _ hy => hm hy⟩
    rcases (h.nonneg _ hx.2).eq_or_lt with he|he
    · exact add_pos_of_nonneg_of_pos he.le (sq_pos_of_pos (D.gradient_norm_pos (h.regular x he.symm)))
    exact add_pos_of_pos_of_nonneg he (sq_nonneg _)
  exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem RegularDomain.upper (h : RegularDomain Ω W F) (D : SmoothInitialData M) :
    ∃ g, Upper D W g := by
  obtain ⟨K,hK,hF⟩ := h.endValue
  obtain ⟨m,hm,hm'⟩ := h.positive_sum D hK
  have hc : Continuous (D.laplacian F) := continuous_iff_continuousAt.mpr
    fun _ => (D.laplacian_smoothAt h.smooth.contMDiffAt).continuousAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let a := max 4 ((C+1)/m)
  have ha' : 4 ≤ a := le_max_left _ _
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha'
  have ham : C+1 ≤ a*m := (div_le_iff₀ hm).mp (le_max_right _ _)
  have htail (x : M) (hx : x ∈ W) (hn : x ∉ K) : boundaryBarrier a (F x) ≤ -1 := by
    have hval := hF x (subset_closure (h.inside (subset_closure hx))) hn
    exact barrier_low (by nlinarith only [hval,ha',mul_le_mul_of_nonneg_left hval ha.le])
  refine ⟨boundaryBarrier a ∘ F,(barrier_smooth a).contMDiff.comp h.smooth,fun x hx => ?_,
    fun x hx => ?_,⟨K,hK,htail⟩,fun x hx ht => ?_⟩
  · rw [comp_apply,boundaryBarrier]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) (h.nonneg _ (subset_closure hx)))))
  · simp [boundaryBarrier,h.boundary hx]
  have haF : a * F x < 1 := lt_of_not_ge fun h' => ht.not_ge (barrier_low h')
  have hx' : x ∈ K := Classical.byContradiction fun hn => ht.not_ge (htail _ hx hn)
  apply barrier_sign D h.smooth ha
  have hu := (le_abs_self (D.laplacian F x)).trans (by simpa using hC x hx' : |D.laplacian F x| ≤ C)
  linarith only [hu,haF,ham,mul_le_mul_of_nonneg_left (hm' x ⟨hx',subset_closure hx⟩) ha.le]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

