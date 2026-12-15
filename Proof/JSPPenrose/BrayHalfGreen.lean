import JSPPenrose.BrayHalfCutTail
import JSPPenrose.CompactInteriorChartPartition

/-! A global compact-test Green identity on the boundaryless double. -/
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

local instance BrayHalfGreenMeas : MeasurableSpace M := borel M
local instance BrayHalfGreenBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


theorem green_integrable (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) :
    Integrable (D.scalarGreenIntegrand f w) D.volume :=
  (D.continuous_integrableOn_compact (D.scalarGreenIntegrand_continuous hf hw)
    hk).integrable_of_forall_notMem_eq_zero
      (fun _ hx => D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport _ _ hx)

theorem green [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) :
    (∫ x, D.scalarGreenIntegrand f w x ∂D.volume) = 0 := by
  classical
  obtain ⟨I,c,ρ,_,hs,_,hone⟩ := exists_compact_interior_chart_partition (tsupport w)
    hk (fun _ _ => hi _)
  let v (i : I) (x : M) := ρ i x * w x
  have hv (i : I) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (v i) :=
    (ρ i).contMDiff.mul hw
  have hvk (i : I) : HasCompactSupport (v i) := hk.mul_left
  have he : (fun x => ∑ i, v i x) = w := by
    ext x
    by_cases hx : x ∈ tsupport w
    · simp only [v,← Finset.sum_mul,hone x hx,one_mul]
    simp [v,image_eq_zero_of_notMem_tsupport hx]
  have hl (i : I) : (∫ x, D.scalarGreenIntegrand f (v i) x ∂D.volume) = 0 :=
    (c i).integral_scalarGreenIntegrand_eq_zero D (fun _ _ => hi _) f (v i) hf (hv i)
      (hvk i) (tsupport_mul_subset_left.trans (hs i))
  have hs' : D.scalarGreenIntegrand f w =
      fun x => ∑ i, D.scalarGreenIntegrand f (v i) x := by
    conv_lhs => rw [← he]
    ext x
    simp only [SmoothInitialData.scalarGreenIntegrand]
    rw [mvfderiv_finset_sum Finset.univ v x (fun i _ => hv i)]
    simp only [sum_apply,Finset.sum_mul,Finset.sum_add_distrib]
  rw [hs',integral_finsetSum Finset.univ (fun i _ => green_integrable D hf (hv i) (hvk i))]
  exact Finset.sum_eq_zero (fun i _ => hl i)

def pairing (D : SmoothInitialData M) (f w : M → ℝ) (x : M) : ℝ :=
  mvfderiv (I:=𝓡∂ 3) w x (D.gradient f x)

omit [T2Space M] in
theorem pairing_continuous (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) :
    Continuous (pairing D f w) := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (pairing D f w) :=
    fun x => hw.contMDiffAt.mvfderiv (D.gradient_smooth (hf.contMDiffAt (x:=x))) (by simp)
  exact h.continuous

theorem green_sign [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) (hpos : ∀ x, 0 ≤ w x * D.laplacian f x) :
    (∫ x, pairing D f w x ∂D.volume) ≤ 0 := by
  have hs : HasCompactSupport (pairing D f w) := by
    apply hk.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    have he : w =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
    rw [pairing,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
    rfl
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  rw [← green D hi hf hw hk]
  exact integral_mono ((pairing_continuous D hf hw).integrable_of_hasCompactSupport hs)
    (green_integrable D hf hw hk) (fun x => le_add_of_nonneg_right (hpos x))
end Diffuse

end JSPPenrose.BrayHalf

