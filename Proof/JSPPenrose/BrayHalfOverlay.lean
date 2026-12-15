import JSPPenrose.BrayHalfQuadratic

/-! Smooth positive-part replacement against a subharmonic barrier decreases energy. -/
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

local instance BrayHalfOverlayMeas : MeasurableSpace M := borel M
local instance BrayHalfOverlayBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


open Classical in
def overlay (W : Set M) (a : ℝ) (g f : M → ℝ) : M → ℝ :=
  W.indicator (fun x => approximation a a (g x - f x))

omit [TopologicalSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem overlay_inside (hx : p ∈ W) (a : ℝ) (f g : M → ℝ) :
    overlay W a g f p = approximation a a (g p - f p) := indicator_of_mem hx _

omit [TopologicalSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem overlay_outside (hx : p ∉ W) (a : ℝ) (f g : M → ℝ) :
    overlay W a g f p = 0 := indicator_of_notMem hx _

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem overlay_test (ho : IsOpen W) (ha : 0 < a)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hk : IsCompact K) (hs : K ⊆ W)
    (hsup : ∀ x ∈ W, a < g x - f x → x ∈ K) :
    Test W (overlay W a g f) := by
  have hsub : tsupport (overlay W a g f) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_cases hm : x ∈ W
    · apply hsup x hm
      exact lt_of_not_ge fun hn => hx ((overlay_inside hm _ _ _).trans (approximation_zero_of_le ha hn))
    exact False.elim (hx (overlay_outside hm _ _ _))
  refine ⟨fun x => ?_,hsub.trans hs,hk.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  by_cases hx : x ∈ W
  · apply ((approximation_contDiff a a).contMDiff.comp
      (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun y => g y - f y) from hg.sub hf)
        |>.contMDiffAt (x:=x)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    exact overlay_inside hy _ _ _
  apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
    contMDiffAt_const).congr_of_eventuallyEq
  exact notMem_tsupport_iff_eventuallyEq.mp fun ht => hx (hs (hsub ht))

theorem overlay_pair (D : SmoothInitialData M) (ho : IsOpen W) (a : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hw : Test W (overlay W a g f)) (x : M) :
    pairing D f (overlay W a g f) x + speed D (overlay W a g f) x ^ 2 ≤
      pairing D g (overlay W a g f) x := by
  by_cases hx : x ∈ W
  · let u := fun y => g y - f y
    have he : overlay W a g f =ᶠ[𝓝 x] approximation a a ∘ u := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact overlay_inside hy _ _ _
    have hv : pairing D g (overlay W a g f) x - pairing D f (overlay W a g f) x =
        slope a a (u x) * speed D u x ^ 2 := by
      rw [← pairing_self,← approximation_deriv,← pairing_comp D u (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u from hg.sub hf)
        (approximation_contDiff a a)]
      unfold pairing
      rw [mvfderiv_eq_of_eventuallyEq he,← map_sub,← gradient_sub D hg hf]
    have ht : speed D (overlay W a g f) x = slope a a (u x) * speed D u x := by
      unfold speed
      rw [D.gradient_eq_of_eventuallyEq he,D.gradient_smooth_scalar_comp
        (approximation_contDiff a a) (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u from hg.sub hf),
        approximation_deriv,D.tangentNorm_smul,abs_of_nonneg (SmoothPositivePartApproximation.slope_nonneg _ _ _)]
    rw [← le_sub_iff_add_le',hv,ht,mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      rw [sq]; exact mul_le_of_le_one_right (SmoothPositivePartApproximation.slope_nonneg _ _ _) (slope_le_one _ _ _)) (sq_nonneg _)
  have he : overlay W a g f =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hw.inside h))
  rw [speed_zero D he,pairing,pairing,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
  simp

theorem overlay_energy [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ho : IsOpen W) (ha : 0 < a)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (he : FiniteEnergy D f)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hw : Test W (overlay W a g f))
    (hs : ∀ x ∈ W, f x < g x → 0 ≤ D.laplacian g x) :
    energy D (advance f 1 (overlay W a g f)) ≤ energy D f := by
  let w := overlay W a g f
  have hz (x : M) : 0 ≤ w x * D.laplacian g x := by
    by_cases hx : x ∈ W
    · rw [show w x = _ from overlay_inside hx a f g]
      by_cases hl : f x < g x
      · exact mul_nonneg (approximation_nonneg ha _) (hs x hx hl)
      rw [approximation_zero_of_le ha ((sub_nonpos.mpr (le_of_not_gt hl)).trans ha.le),zero_mul]
    rw [show w x = 0 from overlay_outside hx _ _ _,zero_mul]
  have hsign := green_sign hi hg hw.smooth hw.compact hz
  have hgrad := hw.finite D
  have hpair := pairing_integrable hf hw.smooth he hgrad
  have hsupp : HasCompactSupport (pairing D g w) := by
    apply hw.compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have h : w =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    apply hx
    rw [pairing,mvfderiv_eq_of_eventuallyEq h,mvfderiv_const]
    rfl
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hg' : Integrable (pairing D g w) D.volume := (pairing_continuous D hg hw.smooth).integrable_of_hasCompactSupport hsupp
  have hcomp := (integral_mono (Integrable.add hpair hgrad) hg'
    (overlay_pair D ho a hf hg hw)).trans hsign
  rw [integral_add' hpair hgrad] at hcomp
  rw [energy_advance hf hw.smooth he hgrad]
  have hn : 0 ≤ energy D w := integral_nonneg (fun _ => sq_nonneg _)
  change (∫ x, pairing D f w x ∂D.volume) + energy D w ≤ 0 at hcomp
  change energy D f + 2*1*(∫ x, pairing D f w x ∂D.volume) + 1^2*energy D w ≤ _
  linarith only [hcomp,hn]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

