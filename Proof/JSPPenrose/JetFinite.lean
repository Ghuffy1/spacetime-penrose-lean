import JSPPenrose.JetMatrix
import JSPPenrose.JetWeakRegularity

/-! Regularity for every component of a finite first order system on a convex chart. -/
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

lemma Equations.system (h : Equations e C Ω R) (he : ∀ v, (∑ k, l k v • e k) = v) :
    Equation (matrix l C) Ω (assemble R) := by
  intro f hf hk ht v
  rw [assemble_matrix,assemble]
  apply Finset.sum_congr rfl
  intro i _
  let g := fun y => f y i
  have hg : ContDiff ℝ ∞ g := (component i).contDiff.comp hf
  have hs : tsupport g ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    exact hx (by simp [g,image_eq_zero_of_notMem_tsupport hn])
  have hv : (fun y => D f y v i) = ∑ k, l k v • (fun y => D g y (e k)) := by
    funext y
    calc
      D f y v i = D g y v := by
        have hd : D g y = (component i).comp (D f y) :=
          ((component i).hasFDerivAt.comp y (hf.differentiable (by simp) y).hasFDerivAt).fderiv
        rw [hd]
        rfl
      _ = _ := by
        conv_lhs => rw [← he v]
        simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  rw [hv,map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul,h i k g hg (hk.of_isClosed_subset (isClosed_tsupport g) hs) (hs.trans ht)]
    rfl

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {a : E}

theorem finite_regularity (A : ∀ i, Action p (R i))
    (hC : ∀ i k j, ContDiff ℝ ∞ (C i k j)) (h : Equations e C Ω R)
    (he : ∀ v, (∑ k, l k v • e k) = v)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (ha : a ∈ closure Ω) :
    ∃ r > (0:ℝ), ∀ i, ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball a r ∩ Ω →
        R i g = ∫ y, g y * u y := by
  classical
  obtain ⟨r,hr,hg⟩ := weak_regularity (joint A) (matrix_reg l hC) (h.system he) ho hc ha
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨u,hu,hs⟩ := hg (Pi.single i 1)
  exact ⟨u,hu,fun g h₁ h₂ h₃ => (assembly_single R g i).symm.trans (hs g h₁ h₂ h₃)⟩

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
