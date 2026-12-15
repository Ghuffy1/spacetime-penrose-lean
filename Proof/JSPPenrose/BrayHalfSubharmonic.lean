import JSPPenrose.BrayHalfGreen
import JSPPenrose.SmoothPositivePartApproximation
import JSPPenrose.ScalarMinimum

/-! Test an everywhere subharmonic scalar function with a bounded smooth function
vanishing at infinity. The proof uses compact truncations of the test. -/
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

local instance BrayHalfSubharmonicMeas : MeasurableSpace M := borel M
local instance BrayHalfSubharmonicBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


open SmoothPositivePartApproximation

variable {a b t : ℝ}

structure Subharmonic (D : SmoothInitialData M) (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  sign : ∀ x, 0 ≤ D.laplacian f x
  integrable : Integrable (D.laplacian f) D.volume

def charge (D : SmoothInitialData M) (f : M → ℝ) : ℝ := ∫ x, D.laplacian f x ∂D.volume

theorem pairing_comp (D : SmoothInitialData M) (f : M → ℝ)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (x : M) :
    pairing D f (χ ∘ w) x = deriv χ (w x) * pairing D f w x := by
  unfold pairing
  rw [← D.gradient_pairing,D.gradient_smooth_scalar_comp hχ hw,
    map_smul,smul_apply,smul_eq_mul,D.gradient_pairing]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem compact_approximation (hw : Tendsto w (cocompact M) (𝓝 0)) (ha : 0 < a) (hb : 0 < b) :
    HasCompactSupport (approximation a b ∘ w) := by
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp (hw.eventually (gt_mem_nhds ha))
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (approximation_zero_of_le hb (le_of_lt (hsub hn)))

theorem Subharmonic.truncated [SigmaCompactSpace M] (hf : Subharmonic D f)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hlim : Tendsto w (cocompact M) (𝓝 0))
    (hpos : ∀ x, w x ∈ Icc (0:ℝ) t)
    (hp : Integrable (pairing D f w) D.volume) (ha : 0 < a) :
    (∫ x, slope a a (w x) * pairing D f w x ∂D.volume) ∈
      Icc (-(t * charge D f)) 0 := by
  let φ := approximation a a ∘ w
  have hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ :=
    (approximation_contDiff a a).contMDiff.comp hw
  have hφk := compact_approximation hlim ha ha
  have he : (fun x => slope a a (w x) * pairing D f w x) = pairing D f φ := by
    ext x
    unfold φ
    rw [pairing_comp D f hw (approximation_contDiff a a),approximation_deriv]
  rw [he]
  have hn (x : M) : 0 ≤ φ x := approximation_nonneg ha _
  have hu (x : M) : φ x ≤ t :=
    (approximation_le_positivePart ha _).trans
      (max_le ((sub_le_self _ ha.le).trans (hpos x).2) ((hpos x).1.trans (hpos x).2))
  refine ⟨?_,green_sign hi hf.smooth hφ hφk (fun x => mul_nonneg (hn x) (hf.sign x))⟩
  have hpair : Integrable (pairing D f φ) D.volume := by
    refine hp.norm.mono' (pairing_continuous D hf.smooth hφ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [← he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (slope_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (slope_le_one _ _ _)
  have h := integral_mono (green_integrable D hf.smooth hφ hφk)
    (hpair.add (hf.integrable.const_mul t)) (fun x =>
      add_le_add_right (mul_le_mul_of_nonneg_right (hu x) (hf.sign x)) (pairing D f φ x))
  rw [green D hi hf.smooth hφ hφk,integral_add' hpair (hf.integrable.const_mul t),
    integral_const_mul] at h
  exact neg_le_iff_add_nonneg.mpr h

omit [T2Space M] in
theorem slope_limit (D : SmoothInitialData M) (f : M → ℝ)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hn : ∀ x, 0 ≤ w x) (x : M) :
    Tendsto (fun a => slope a a (w x) * pairing D f w x) (𝓝[>] (0:ℝ))
      (𝓝 (pairing D f w x)) := by
  apply tendsto_const_nhds.congr'
  rcases (hn x).eq_or_lt with h|h
  · have hmin : IsLocalMin w x := Eventually.of_forall (fun _ => h.ge.trans (hn _))
    have hz := SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum w
      (hw.mdifferentiable (by simp) _) (hi x) hmin
    simp [pairing,hz]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos h))] with a ha hb
  rw [slope_one_of_add_le (show 0 < a from ha) (by linarith only [le_of_lt hb]),one_mul]

theorem Subharmonic.test [SigmaCompactSpace M] (hf : Subharmonic D f)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hlim : Tendsto w (cocompact M) (𝓝 0))
    (hpos : ∀ x, w x ∈ Icc (0:ℝ) t)
    (hp : Integrable (pairing D f w) D.volume) :
    (∫ x, pairing D f w x ∂D.volume) ∈ Icc (-(t * charge D f)) 0 := by
  let G := fun a x => slope a a (w x) * pairing D f w x
  have hm (a : ℝ) : Continuous (G a) :=
    ((slope_contDiff a a).continuous.comp hw.continuous).mul (pairing_continuous D hf.smooth hw)
  have hl : Tendsto (fun a => ∫ x, G a x ∂D.volume) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, pairing D f w x ∂D.volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖pairing D f w x‖)
      (Eventually.of_forall fun a => (hm a).aestronglyMeasurable) _ hp.norm
    · exact Eventually.of_forall (slope_limit D f hi hw (fun x => (hpos x).1))
    refine Eventually.of_forall fun a => Eventually.of_forall fun x => ?_
    unfold G
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (slope_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (slope_le_one _ _ _)
  exact isClosed_Icc.mem_of_tendsto hl ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ ha =>
    hf.truncated hi hw hlim hpos hp ha)
end Diffuse

end JSPPenrose.BrayHalf

