import JSPPenrose.JetUniform

/-! Smooth dependence of a compact family in the uniform norm, with the derivative computed pointwise. -/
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

variable {E : Type} {F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ

def family (p : C(K,G)) {a : E × G → F} (ha : Continuous a) : C(E,C(K,F)) :=
  ContinuousMap.curry ⟨fun q : E × K => a (q.1,p q.2),
    ha.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [CompactSpace K] in
lemma family_apply (p : C(K,G)) {a : E × G → F} (ha : Continuous a) (x : E) (t : K) :
    family p ha x t = a (x,p t) := rfl

def first (a : E × G → F) (q : E × G) :=
  (D a q).comp (ContinuousLinearMap.inl ℝ E G)

lemma first_smooth {a : E × G → F} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (first a) :=
  (ha.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).clm_comp contDiff_const

lemma family_deriv (p : C(K,G)) {a : E × G → F} (ha : ContDiff ℝ ∞ a) (x : E) :
    HasFDerivAt (family p ha.continuous)
      (switch (family p (first_smooth ha).continuous x)) x := by
  apply uniform_derivative (family p (first_smooth ha).continuous).continuous
  intro y t
  have he : HasFDerivAt (fun z => (z,p t)) (ContinuousLinearMap.inl ℝ E G) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (p t) y)
  exact ((ha.differentiable (by simp) _).hasFDerivAt).comp y he

theorem family_smooth (p : C(K,G)) {a : E × G → F} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (family p ha.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (family p ha.continuous).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun y => (family_deriv p ha y).differentiableAt,by simp,?_⟩
    have he : D (family p ha.continuous) =
        switch ∘ family p (first_smooth ha).continuous :=
      funext fun y => (family_deriv p ha y).fderiv
    rw [he]
    exact (switch (E := E) (F := F) (K := K)).contDiff.comp (ih (first_smooth ha))

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
