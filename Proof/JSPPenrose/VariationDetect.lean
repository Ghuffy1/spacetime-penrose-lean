import JSPPenrose.VariationBump

/-! At a free point with nonzero trace one smooth normal displacement has positive integral on that cut and nonnegative integral on all cuts. -/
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

local instance cutMeasurable : MeasurableSpace X := borel X
local instance cutBorel : BorelSpace X := ⟨rfl⟩
variable {F : TraceFamily X T}

structure Area (F : TraceFamily X T) where
  μ : T → Measure X
  carried : ∀ t, ∀ᵐ x ∂μ t, x ∈ F.surface t
  charges : ∀ t x, x ∈ F.surface t → ∀ U ∈ 𝓝 x, 0 < μ t U
  integrable : ∀ (f : X → ℝ), InteriorTest f →
    ∀ t, Integrable (fun x => f x * F.trace t x) (μ t)

namespace Area
variable (B : Area F)

def normal (f : X → ℝ) (t : T) := ∫ x, f x * F.trace t x ∂B.μ t

def detector (f : F.Detect) := B.normal f.val

omit [T2Space X] [CompactSpace T] in
lemma sign (f : F.Detect) (t : T) : 0 ≤ B.detector f t :=
  integral_nonneg_of_ae ((B.carried t).mono fun y hy => f.property.2 t y hy)

omit [T2Space X] [CompactSpace T] in
lemma positive (f : F.Detect) (hi : x ∈ (𝓡∂ 3).interior X)
    (ht : x ∈ F.surface t) (hp : 0 < f.val x * F.trace t x) :
    0 < B.detector f t := by
  rw [detector,normal,integral_pos_iff_support_of_nonneg_ae
    ((B.carried t).mono fun y hy => f.property.2 t y hy) (B.integrable _ f.property.1 t)]
  have hu : ContinuousWithinAt (F.trace t) ((𝓡∂ 3).interior X ∩ F.surface t) x := by
    have h := (F.regular (x,t) ⟨hi,ht⟩).comp (f := fun y : X => (y,t)) (x := x)
      ((continuous_id.prodMk (continuous_const (y := t))).continuousWithinAt)
      (show MapsTo (fun y : X => (y,t)) ((𝓡∂ 3).interior X ∩ F.surface t)
        {p | p.1 ∈ (𝓡∂ 3).interior X ∧ p.1 ∈ F.surface p.2} from fun _ h => h)
    exact h
  have ha := (f.property.1.1.continuous.continuousWithinAt.mul hu).eventually (lt_mem_nhds hp)
  rw [eventually_nhdsWithin_iff] at ha
  have hb : ∀ᶠ y in 𝓝 x, y ∈ F.surface t → 0 < f.val y * F.trace t y := by
    filter_upwards [ha,((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hi] with y hy h₁
    exact fun h₂ => hy ⟨h₁,h₂⟩
  refine (B.charges t x ht _ hb).trans_le (measure_mono_ae ?_)
  filter_upwards [B.carried t] with y hy h
  exact (show 0 < f.val y * F.trace t y from h hy).ne'

lemma detect (hi : x ∈ (𝓡∂ 3).interior X) (ht : x ∈ F.surface t)
    (hn : F.trace t x ≠ 0) : ∃ f, 0 < B.detector f t := by
  obtain ⟨f,hf⟩ := F.signed_bump hi ht hn
  exact ⟨f,B.positive f hi ht hf⟩

end Area
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
