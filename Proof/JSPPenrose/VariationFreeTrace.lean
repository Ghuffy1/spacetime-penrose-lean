import JSPPenrose.VariationDetect

/-! The common zero set of the detecting integrals consists exactly of the cuts whose free trace vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [TopologicalSpace T] [CompactSpace T] {x : X} {t : T}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

attribute [local instance] cutMeasurable cutBorel
variable {F : TraceFamily X T}

namespace Area
variable (B : Area F) {c : ℝ}

def FreeZero (F : TraceFamily X T) (t : T) :=
  ∀ x ∈ (𝓡∂ 3).interior X, x ∈ F.surface t → F.trace t x = 0

lemma good_iff : t ∈ Good B.detector ↔ FreeZero F t := by
  constructor
  · intro h x hi ht
    by_contra hn
    obtain ⟨f,hf⟩ := B.detect hi ht hn
    exact hf.ne' (h f)
  intro h f
  change (∫ x, f.val x * F.trace t x ∂B.μ t) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [B.carried t] with x hx
  by_cases he : f.val x = 0
  · exact mul_eq_zero.mpr (.inl he)
  exact mul_eq_zero.mpr (.inr (h x (f.property.1.2.2 (subset_closure he)) hx))

def SliceTests (B : Area F) (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) (c : ℝ) :=
  ∀ f, InteriorTest f → Continuous (B.normal f) ∧ Approx U c (B.normal f)

omit [T2Space X] [CompactSpace T] in
lemma detects (h : B.SliceTests U c) : Detects U c B.detector :=
  ⟨fun f => (h f.val f.property.1).1,B.sign,fun f => (h f.val f.property.1).2⟩

lemma good_support (h : B.SliceTests U c) (hc : 0 < c) (M : Multipliers U)
    (ht : t ∈ M.area.support) : FreeZero F t :=
  B.good_iff.mp ((B.detects h).good hc M ht)

theorem maximal [Nonempty T] (h : B.SliceTests U c) (hc : 0 < c)
    (hs : Strong U) (hf : Forbidden U) {V : T → ℝ} (hv : Continuous V) :
    ∃ t, FreeZero F t ∧ ∀ y, FreeZero F y → V y ≤ V t := by
  obtain ⟨t,ht,hmax⟩ := (B.detects h).choose hc hs hf hv
  exact ⟨t,B.good_iff.mp ht,fun y hy => hmax y (B.good_iff.mpr hy)⟩

end Area
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
