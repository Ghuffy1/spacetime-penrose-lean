import JSPPenrose.CutSort

/-! The two smoothed cuts together cost no more total variation than the original pair. -/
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

variable {η : X → ℝ}

open SmoothPositivePartApproximation

lemma sort_speed (D : SmoothInitialData X) (hf : C∞ f) (hg : C∞ g) (ε : ℝ) (x : X) :
    speed D (lo ε f g) x + speed D (hi ε f g) x ≤ speed D f x + speed D g x := by
  let q := approximation 0 ε
  let z := fun y => f y - g y
  let r := deriv q (z x)
  obtain ⟨hl,hr⟩ : 0 ≤ r ∧ r ≤ 1 := approximation_deriv_bounds _ _ _
  have hz : C∞ z := hf.sub hg
  have hq := approximation_contDiff 0 ε
  have hs : C∞ (q ∘ z) := hq.contMDiff.comp hz
  have hD : D.gradient (q ∘ z) x = r • (D.gradient f x - D.gradient g x) := by
    rw [D.gradient_smooth_scalar_comp hq hz,D.gradient_sub f g hf hg]
  have ha : D.gradient (lo ε f g) x =
      (1-r) • D.gradient f x + r • D.gradient g x := by
    change D.gradient (fun y => f y - (q ∘ z) y) x = _
    rw [D.gradient_sub f _ hf hs,hD,smul_sub,sub_smul,one_smul]
    abel
  have hb : D.gradient (hi ε f g) x =
      (1-r) • D.gradient g x + r • D.gradient f x := by
    change D.gradient (fun y => g y + (q ∘ z) y) x = _
    rw [JSPPenrose.AMOuter.Gradient.grad_add D hg hs,hD,smul_sub,sub_smul,one_smul]
    abel
  unfold speed
  rw [ha,hb]
  apply (add_le_add (triangle D x _ _) (triangle D x _ _)).trans
  simp only [D.tangentNorm_smul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hr)]
  exact le_of_eq (by ring)

lemma submodular (D : SmoothInitialData X) (hf : Admissible f) (hg : Admissible g)
    (hε : 0 < ε) :
    total D (lo ε f g) + total D (hi ε f g) ≤ total D f + total D g := by
  obtain ⟨hl,hh⟩ := sort hε hf hg
  have he := integral_mono
    ((int_speed D hl.unit.1 hl.compact).add (int_speed D hh.unit.1 hh.compact))
    ((int_speed D hf.unit.1 hf.compact).add (int_speed D hg.unit.1 hg.compact))
    (sort_speed D hf.unit.1 hg.unit.1 ε)
  rw [integral_add' (int_speed D hl.unit.1 hl.compact) (int_speed D hh.unit.1 hh.compact),
    integral_add' (int_speed D hf.unit.1 hf.compact) (int_speed D hg.unit.1 hg.compact)] at he
  exact he

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
