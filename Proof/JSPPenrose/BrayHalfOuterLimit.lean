import JSPPenrose.BrayHalfOuterCut

/-! A distributional inequality on an exterior with vanishing diffuse residual,
obtained by interior approximation of the test function. -/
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

local instance BrayHalfOuterLimitMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterLimitBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}


theorem gap_limit (D : SmoothInitialData M) (hne : ∃ f, Transition W f) {a C : ℝ}
    (hb : ∀ f, Transition W f → a ≤ C * (cost D (fun _ => 1) f - area D W (fun _ => 1))) :
    a ≤ 0 := by
  by_contra! h
  have hp : 0 < |C| + 1 := by positivity
  obtain ⟨f,hf,hl⟩ := near D (fun _ => 1) hne (div_pos h hp)
  have he := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (lt_add_one _).le)
    (sub_nonneg.mpr (area_le D (fun _ => 1) hf))
  apply (lt_irrefl a)
  refine ((hb _ hf).trans he).trans_lt ?_
  rw [mul_comm,← lt_div_iff₀ hp]
  linarith only [hl]

theorem min_bound (hne : ∃ f, Transition W f)
    (hθ : Continuous θ) (hk : HasCompactSupport θ)
    (hw : Controlled D W (fun _ => 1) w) (hs : tsupport w ⊆ W)
    {C : ℝ} (hb : ∀ f, Transition W f →
      (∫ x, f x * θ x ∂D.volume) ≤ C * (cost D (fun _ => 1) f - area D W (fun _ => 1))) :
    (∫ x in W, min (θ x) (w x) ∂D.volume) ≤ 0 := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  obtain ⟨B,hB⟩ := hw.bound
  apply gap_limit D hne (C:=C+B)
  intro f hf
  have hi : Integrable (fun x => f x * θ x) D.volume :=
    (hf.smooth.continuous.mul hθ).integrable_of_hasCompactSupport hk.mul_left
  have hj := hw.integrable hf
  have hm : Integrable (fun x => min (θ x) (w x)) D.volume :=
    (hθ.integrable_of_hasCompactSupport hk).inf (hw.cont.integrable_of_hasCompactSupport hw.compact)
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hb _ hf) (hB _ hf))
  rw [← integral_add hi hj,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=W)
    (f:=fun x => f x * θ x + (1-f x) * w x) ?_]
  · apply integral_mono hm.integrableOn (hi.add hj).integrableOn
    intro x
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (θ x) (w x)) (hf.bounds x).1
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (θ x) (w x))
      (sub_nonneg.mpr (hf.bounds x).2)
    simp only [Pi.add_apply]
    linarith only [h₁,h₂]
  intro x hx
  simp [hf.zero x hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]

theorem interior_min_limit (D : SmoothInitialData M) (hg : Continuous g)
    (hθ : Continuous θ) (hk : HasCompactSupport θ)
    (hb : ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ outside g →
      (∫ x in outside g, min (θ x) (w x) ∂D.volume) ≤ 0) :
    (∫ x in outside g, θ x ∂D.volume) ≤ 0 := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  let w (n : ℕ) := fun x => Diffuse.rise (t n) (t n) (g x) * θ x
  have hw (n : ℕ) : Continuous (w n) := ((Diffuse.rise_smooth (t n) (t n)).continuous.comp hg).mul hθ
  have hs (n : ℕ) : tsupport (w n) ⊆ outside g := by
    refine Subset.trans (b:={x | t n ≤ g x}) ?_ (fun _ hx => (ht n).trans_le hx)
    apply closure_minimal _ (isClosed_le continuous_const hg)
    intro x hx
    change t n ≤ g x
    by_contra hn
    exact hx (by simp [w,Diffuse.rise_low (ht n) (le_of_not_ge hn)])
  have hi : Integrable (fun x => ‖θ x‖) (D.volume.restrict (outside g)) :=
    (hθ.integrable_of_hasCompactSupport hk).norm.integrableOn
  have htend : Tendsto (fun n => ∫ x in outside g, min (θ x) (w n x) ∂D.volume)
      atTop (𝓝 (∫ x in outside g, θ x ∂D.volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖θ x‖)
      (fun n => (hθ.min (hw n)).aestronglyMeasurable) hi ?_ ?_
    swap
    · filter_upwards [ae_restrict_mem (isOpen_lt continuous_const hg).measurableSet] with x hx
      have hp : 0 < g x := hx
      have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_const_nhds.congr'
      filter_upwards [(ht'.add ht').eventually (gt_mem_nhds (show 0+0 < g x by simpa using hp))] with n hn
      simp only [w,Diffuse.rise_high (ht n) (le_of_lt hn),one_mul,min_self]
    intro n
    filter_upwards with x
    rcases min_choice (θ x) (w n x) with h | h
    · rw [h]
    rw [h]
    unfold w
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Diffuse.rise (t n) (t n) (g x) from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  exact le_of_tendsto htend (Eventually.of_forall fun n => hb (w n) (hw n) hk.mul_left (hs n))

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

