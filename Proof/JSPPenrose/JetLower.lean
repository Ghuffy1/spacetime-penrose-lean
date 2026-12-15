import JSPPenrose.JetFinite

/-! Closure of finite linear combinations of component actions with smooth coefficients on successively smaller test domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


open scoped Instances
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : C(K,E)} {Ω : Set E} {R : ι → (E → ℝ) →ₗ[ℝ] ℝ}

variable {e : κ → E} {l : κ → E →L[ℝ] ℝ} {C : ι → κ → ι → E → ℝ}

variable {a : E} {g h : E → ℝ} {U V W : (E → ℝ) → ℝ} {c : ℝ}

structure Test (Ω : Set E) (g : E → ℝ) : Prop where
  reg : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  supp : tsupport g ⊆ Ω

lemma Test.mul (hg : Test Ω g) (hh : ContDiff ℝ ∞ h) : Test Ω (fun y => g y * h y) := by
  have ht : tsupport (fun y => g y * h y) ⊆ tsupport g := by
    apply closure_minimal _ (isClosed_tsupport g)
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  exact ⟨hg.reg.mul hh,hg.compact.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hg.supp⟩

def Lower (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (a : E) (Ω : Set E) (U : (E → ℝ) → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) ∧
    ∀ g, Test (ball a r ∩ Ω) g → U g = ∑ i, R i (fun y => g y * c i y)

namespace Lower

lemma congr (h : Lower R a Ω U)
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ g, Test (ball a r ∩ Ω) g → U g = V g) :
    Lower R a Ω V := by
  filter_upwards [h,he] with r hr hr'
  obtain ⟨c,hc,hg⟩ := hr
  exact ⟨c,hc,fun g ht => (hr' g ht).symm.trans (hg g ht)⟩

lemma entry (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (a : E) (Ω : Set E) (i : ι) :
    Lower R a Ω (R i) := by
  classical
  refine Eventually.of_forall fun r => ⟨fun j _ => if i = j then 1 else 0,
    fun j => contDiff_const,?_⟩
  intro g _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hn
    simp [Ne.symm hn]
    exact (map_zero (R j))
  · simp

lemma add (h₁ : Lower R a Ω U) (h₂ : Lower R a Ω V) :
    Lower R a Ω (fun g => U g + V g) := by
  filter_upwards [h₁,h₂] with r ha hb
  obtain ⟨u,hu,hg⟩ := ha
  obtain ⟨v,hv,hg'⟩ := hb
  refine ⟨fun i y => u i y + v i y, fun i => (hu i).add (hv i),?_⟩
  intro f hf
  rw [hg _ hf,hg' _ hf,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← map_add]
    apply congrArg (R i)
    funext
    simp [mul_add]

lemma scale (b : ℝ) (h : Lower R a Ω U) : Lower R a Ω (fun g => b * U g) := by
  filter_upwards [h] with r ha
  obtain ⟨u,hu,hg⟩ := ha
  refine ⟨fun i y => b * u i y,fun i => contDiff_const.mul (hu i),?_⟩
  intro f hf
  rw [hg _ hf,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← smul_eq_mul,← map_smul]
    apply congrArg (R i)
    funext
    simp [mul_left_comm]

lemma sub (h₁ : Lower R a Ω U) (h₂ : Lower R a Ω V) :
    Lower R a Ω (fun g => U g - V g) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (h₁.add (h₂.scale (-1)))

lemma multiply (hU : Lower R a Ω U) (hh : ContDiff ℝ ∞ h) :
    Lower R a Ω (fun g => U (fun y => g y * h y)) := by
  filter_upwards [hU] with r ha
  obtain ⟨u,hu,hg⟩ := ha
  refine ⟨fun i y => h y * u i y,fun i => hh.mul (hu i),fun f hf => ?_⟩
  simpa only [mul_assoc] using hg _ (hf.mul hh)

end Lower

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
