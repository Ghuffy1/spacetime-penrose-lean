import JSPPenrose.BrayHalfTruncate

/-! Compactly supported truncation tests bound the energy in every sublevel by its charge. -/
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

local instance BrayHalfLevelMeas : MeasurableSpace M := borel M
local instance BrayHalfLevelBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


open SmoothPositivePartApproximation
variable {a t : ℝ} {η : M → ℝ}

def shellTest (η f : M → ℝ) (a t : ℝ) (x : M) : ℝ :=
  η x * capTest a t (1-f x)

def shellEnergy (D : SmoothInitialData M) (f : M → ℝ) (a t : ℝ) (x : M) : ℝ :=
  capSlope a t (1-f x) * speed D f x ^ 2

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem shell_bound (hη : Cutoff Ω η) (f : M → ℝ) (ha : 0 < a) (hat : a ≤ t)
    (x : M) : shellTest η f a t x ≤ t :=
  (mul_le_of_le_one_left (cap_bound ha hat _).1 (hη.bounds x).2).trans (cap_bound ha hat _).2

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem shell_compact (hf : EndCutoff Ω f) (hη : Cutoff Ω η) (ha : 0 < a) (hat : a ≤ t) :
    HasCompactSupport (shellTest η f a t) := by
  obtain ⟨K,hK,hg⟩ := hf.limit a ha
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  apply hx
  by_cases hm : x ∈ closure Ω
  · simp [shellTest,cap_low ha hat (hg _ hm hn)]
  simp [shellTest,hη.zero x (fun hx => hm (subset_closure hx))]

theorem shell_pairing (D : SmoothInitialData M) (hf : EndCutoff Ω f)
    (hne : ∀ x ∈ tsupport f, η =ᶠ[𝓝 x] (fun _ => 1))
    (a t : ℝ) (x : M) :
    pairing D f (shellTest η f a t) x = -shellEnergy D f a t x := by
  by_cases hx : x ∈ tsupport f
  · let F : M → ℝ := fun z => 1-f z
    have he : shellTest η f a t =ᶠ[𝓝 x] capTest a t ∘ F := by
      filter_upwards [hne x hx] with y hy
      rw [shellTest,hy,one_mul]
      rfl
    have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F := contMDiff_const.sub hf.smooth
    have hg : pairing D f F x = -(speed D f x ^ 2) := by
      unfold pairing F speed
      rw [mvfderiv_fun_sub mdifferentiableAt_const (hf.smooth.mdifferentiable (by simp) _),
        mvfderiv_const,zero_sub,neg_apply,← D.gradient_pairing,D.tangentNorm_sq]
    have h : pairing D f (shellTest η f a t) x = pairing D f (capTest a t ∘ F) x := by
      rw [pairing,mvfderiv_eq_of_eventuallyEq he]
      rfl
    rw [h,pairing_comp D f hF (cap_smooth _ _),cap_deriv,hg,mul_neg]
    rfl
  have ht : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz := speed_zero D ht
  have hv : D.gradient f x = 0 := (D.tangentNorm_eq_zero_iff _ _).mp hz
  simp [pairing,shellEnergy,hv,hz]

theorem shell_limit (D : SmoothInitialData M) [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ho : IsOpen Ω) (hf : EndCutoff Ω f) (hs : Subharmonic D f)
    (ha : 0 < a) (hat : a ≤ t) :
    (∫⁻ x, ENNReal.ofReal (shellEnergy D f a t x) ∂D.volume) ≤
      ENNReal.ofReal (t * charge D f) := by
  obtain ⟨η,hη,hne⟩ := hf.padding ho
  let w := shellTest η f a t
  have hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w := hη.smooth.mul
    ((cap_smooth _ _).contMDiff.comp (contMDiff_const.sub hf.smooth))
  have hk : HasCompactSupport w := shell_compact hf hη ha hat
  have hG := green_integrable D hf.smooth hw hk
  have hL : Continuous (D.laplacian f) := by
    have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (D.laplacian f) :=
      fun _ => D.laplacian_smoothAt hf.smooth.contMDiffAt
    exact h.continuous
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hI : Integrable (fun x => w x * D.laplacian f x) D.volume :=
    (hw.continuous.mul hL).integrable_of_hasCompactSupport hk.mul_right
  have he : shellEnergy D f a t = (fun x => w x * D.laplacian f x) - D.scalarGreenIntegrand f w := by
    ext x
    change _ = w x * D.laplacian f x - (pairing D f w x + w x * D.laplacian f x)
    rw [shell_pairing D hf hne]
    ring
  have hint : Integrable (shellEnergy D f a t) D.volume := he.symm ▸ hI.sub hG
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ =>
    mul_nonneg (capSlope_nonneg ha hat _) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  rw [he,integral_sub' hI hG,green D hi hf.smooth hw hk,sub_zero,charge,← integral_const_mul]
  exact integral_mono hI (hs.integrable.const_mul t)
    (fun x => mul_le_mul_of_nonneg_right (shell_bound hη f ha hat x) (hs.sign x))
end Diffuse

end JSPPenrose.BrayHalf

