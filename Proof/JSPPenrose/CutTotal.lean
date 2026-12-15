import JSPPenrose.CutCoarea
import JSPPenrose.BrayHalfDiffuse

/-! Total variation of each smooth scalar transition bounds the least enclosing area. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

def total (D : SmoothInitialData X) (f : X → ℝ) := ∫ x, speed D f x ∂D.volume

lemma speed_supp (D : SmoothInitialData X) (hc : HasCompactSupport f) :
    HasCompactSupport (speed D f) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
    exact of_not_not fun h => hy (subset_closure h)
  exact hx (BrayHalf.Diffuse.speed_zero D he)

lemma speed_cont (D : SmoothInitialData X) (hf : C∞ f) : Continuous (speed D f) :=
  D.defining_gradient_norm_continuous _ hf

lemma int_speed (D : SmoothInitialData X) (hf : C∞ f) (hc : HasCompactSupport f) :
    Integrable (speed D f) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (speed_cont D hf).integrable_of_hasCompactSupport (speed_supp D hc)

lemma Admissible.lower [SecondCountableTopology X] (h : Admissible f) (D : SmoothInitialData X) :
    D.minimumSmoothEnclosingArea ≤ total D f := by
  have hco : ENNReal.ofReal (total D f) =
      ∫⁻ t : ℝ, D.surfaceAreaMeasure {x | f x = t} := by
    rw [h.coarea D,total,ofReal_integral_eq_lintegral_ofReal (int_speed D h.unit.1 h.compact)
      (Eventually.of_forall fun x => D.tangentNorm_nonneg _ _)]
    rfl
  apply le_of_not_gt
  intro hn
  have hn' : 0 ≤ total D f := integral_nonneg (fun _ => D.tangentNorm_nonneg _ _)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn').mpr hn |>.not_ge
  rw [hco]
  let I := Ioo (0:ℝ) 1
  calc
    _ = ∫⁻ _ in I, ENNReal.ofReal D.minimumSmoothEnclosingArea := by simp [I,Real.volume_Ioo]
    _ ≤ ∫⁻ t in I, D.surfaceAreaMeasure {x | f x = t} := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo,h.ae.filter_mono ae_restrict_le] with t ht hr
      obtain ⟨C,hC,hs⟩ := h.cut ht hr
      have ha := D.minimumSmoothEnclosingArea_le C hC
      rw [← hs]
      exact (ENNReal.ofReal_le_ofReal ha).trans_eq (C.ofReal_realArea D)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
