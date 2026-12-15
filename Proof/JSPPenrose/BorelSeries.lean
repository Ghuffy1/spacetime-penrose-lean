import JSPPenrose.BorelWeights
import JSPPenrose.BorelMonomial

/-! A smooth sum representing the prescribed sequence of normal derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow.Face.Jets
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Face E) {f g : E → F} {x : E}


variable [CompleteSpace F]

theorem realize {u b : ℕ → E → F} (hs : ∀ n, ContDiff ℝ ∞ (u n))
    (hc : ∀ n, HasCompactSupport (u n)) (hm : ∀ n, Monomial A n (u n) (b n)) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ ∀ k x, A.t x = 0 → jet A G k x = b k x := by
  obtain ⟨r,v,hr,hv,hb⟩ := weights A hs hc
  let z (n : ℕ) := rescale A n (r n) (u n)
  have hz (n) : ContDiff ℝ ∞ (z n) := rescale_reg A (hs n) _ _
  have hq (n) : Monomial A n (z n) (b n) := rescale_monomial A (hr n) (hm n)
  have ht (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (v k) := hv k
  have hw (k n : ℕ) (x : E) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (z n) x‖ ≤ v k n := hb k n x
  let G := fun y => ∑' n, z n y
  have hG : ContDiff ℝ ∞ G := contDiff_tsum (N := ⊤) hz ht hw
  refine ⟨G,hG,fun k x hx => ?_⟩
  have ha : Summable (fun n => iteratedFDeriv ℝ k (z n) x) :=
    .of_norm_bounded (hv k) fun n => hb k n x
  have he : iteratedFDeriv ℝ k G x = ∑' n, iteratedFDeriv ℝ k (z n) x :=
    iteratedFDeriv_tsum_apply (N := ⊤) hz ht hw le_top x
  have hl := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F
    (fun _ => A.e)).map_tsum ha
  change (∑' n, iteratedFDeriv ℝ k (z n) x) (fun _ => A.e) =
    ∑' n, iteratedFDeriv ℝ k (z n) x (fun _ => A.e) at hl
  rw [full A hG k (on A hx)]
  dsimp only
  rw [he,hl,tsum_eq_single k,coefficient A (hz k) (hq k) k hx,ite_eq_left rfl]
  intro n hn
  rw [coefficient A (hz n) (hq n) k hx,ite_eq_right (Ne.symm hn)]

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
