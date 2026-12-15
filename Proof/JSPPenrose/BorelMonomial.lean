import JSPPenrose.BorelScale
import JSPPenrose.BorelDirection

/-! Rescaling preserves a prescribed monomial on each line transverse to the face. -/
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


def Monomial (n : ℕ) (g : E → F) (b : E → F) :=
  ∀ x, A.t x = 0 → (fun t : ℝ => g (x + t • A.e)) =ᶠ[𝓝 0]
    fun t => t ^ n • ((n.factorial : ℝ)⁻¹ • b x)

lemma rescale_monomial {n : ℕ} {r : ℝ} {b : E → F} (hr : 1 ≤ r) (h : Monomial A n g b) :
    Monomial A n (rescale A n r g) b := by
  intro y hy
  have ht : Tendsto (fun t : ℝ => r*t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_mul r
  filter_upwards [ht.eventually (h y hy)] with t hs
  change g (y + (r*t) • A.e) = (r*t)^n • _ at hs
  change (r ^ n)⁻¹ • g (stretch A r (y + t • A.e)) = _
  rw [stretch_line A hy,hs,mul_pow,mul_smul,
    inv_smul_smul₀ (pow_ne_zero n (zero_lt_one.trans_le hr).ne')]

lemma coefficient {n : ℕ} {b : E → F} (hg : ContDiff ℝ ∞ g) (h : Monomial A n g b)
    (k : ℕ) (hx : A.t x = 0) :
    iteratedFDeriv ℝ k g x (fun _ => A.e) = if k = n then b x else 0 := by
  have ht : ContDiffAt ℝ k (fun t : ℝ => t^n) 0 := contDiffAt_id.pow _
  rw [← along A hg,(h x hx).iteratedDeriv_eq k,iteratedDeriv_smul_const ht,
    iteratedDeriv_fun_pow_zero]
  split_ifs
  · rw [smul_inv_smul₀ (by positivity)]
  exact zero_smul _ _

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
