import JSPPenrose.TwistTaylor
import JSPPenrose.TwistProjected

/-! Uniform gradient control by the nonnegative Killing norm on compact interior sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open scoped Develop.Instances

lemma upper_norm {F : Type} [NormedAddCommGroup F] {f : SpatialPoint → F}
    {y : SpatialPoint} (h : ContinuousAt f y) :
    ∀ᶠ z in 𝓝 y, ‖f z‖ < ‖f y‖ + 1 :=
  h.norm.eventually (gt_mem_nhds (lt_add_one _))

lemma grad_in_chart (d : SmoothInitialData X) (c : SmoothCoordinateChart X)
    {f : X → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hx : x ∈ c.chart.source) :
    gradientSq d f x ≤ ‖(form c d (c.chart x)).inverse‖ *
      ‖fderiv ℝ (f ∘ c.chart.symm) (c.chart x)‖^2 := by
  have hy := c.chart.map_source hx
  let v := fderiv ℝ (f ∘ c.chart.symm) (c.chart x)
  let A := (form c d (c.chart x)).inverse
  have hv : A v = c.vectorInCoordinates (d.gradient f) (c.chart x) := by
    apply (form_inverse c d hy).inverse_apply_eq.mpr
    ext w
    rw [form_at,c.inverseDifferential_vectorInCoordinates _ hy,d.gradient_pairing]
    exact partial_scalar c hy ((hf _).mdifferentiableAt (by simp)) w
  have he : gradientSq d f x = v (A v) := by
    rw [hv]
    unfold v
    rw [partial_scalar c hy ((hf _).mdifferentiableAt (by simp)),
      c.inverseDifferential_vectorInCoordinates _ hy,c.chart.left_inv hx,
      gradientSq,d.gradient_pairing]
  calc
    _ = _ := he
    _ ≤ ‖v (A v)‖ := Real.le_norm_self _
    _ ≤ ‖v‖ * ‖A v‖ := v.le_opNorm _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖v‖^2 := by ring

lemma local_gradient (d : SmoothInitialData X) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ z, 0 ≤ f z)
    (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, gradientSq d f z ≤ C * f z := by
  let c := interiorSmoothCoordinateChart x
  have hs : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hx
  have ht := c.chart.map_source hs
  have hc := c.chart.continuousAt hs
  have hreg : ∀ᶠ y in 𝓝 (c.chart x), ContDiffAt ℝ ∞ (f ∘ c.chart.symm) y := by
    filter_upwards [c.chart.open_target.mem_nhds ht] with y hy
    exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp y
      (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)))
  obtain ⟨C,hC,he⟩ := gradient_estimate (fun y => hn (c.chart.symm y)) hreg
  let B := ‖(form c d (c.chart x)).inverse‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hi : ContinuousAt (fun y => (form c d y).inverse) (c.chart x) :=
    (form_inverse c d ht).contDiffAt_map_inverse (n := ∞) |>.continuousAt.comp
      (form_smooth c d ht).continuousAt
  have hb : ∀ᶠ y in 𝓝 (c.chart x), ‖(form c d y).inverse‖ < B :=
    upper_norm (f := fun y => (form c d y).inverse) hi
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [c.chart.open_source.mem_nhds hs,hc.eventually he,hc.eventually hb]
    with z hz h1 h2
  rw [c.chart.left_inv hz] at h1
  rw [mul_assoc]
  exact (grad_in_chart d c hf hz).trans (mul_le_mul h2.le h1 (sq_nonneg _) hB.le)

lemma compact_gradient (d : SmoothInitialData X) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ z, 0 ≤ f z)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, gradientSq d f z ≤ C * f z := by
  refine hc.induction_on (p := fun A => ∃ C : ℝ, 0 < C ∧ ∀ z ∈ A, gradientSq d f z ≤ C * f z)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨C,hC,he⟩
    exact ⟨C,hC,fun z hz => he z (h hz)⟩
  · rintro s t ⟨C,hC,he⟩ ⟨B,hB,hf'⟩
    refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
    rintro z (hz|hz)
    · exact (he _ hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn z))
    exact (hf' _ hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn z))
  intro z hz
  obtain ⟨C,hC,he⟩ := local_gradient d hf hn (hi hz)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds he,C,hC,fun _ hv => hv⟩

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
