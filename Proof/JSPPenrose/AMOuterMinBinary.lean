import JSPPenrose.AMOuterMinPhase

/-! An open side missing a phase of every late cut misses that phase of the local L¹ limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

variable {Λ : ℕ → Set M} {i : ℕ → ℕ}

structure BinaryLimit (D : SmoothInitialData M) (E : Set M) (Λ : ℕ → Set M) : Prop where
  measurable : MeasurableSet E
  terms : ∀ n, MeasurableSet (Λ n)
  converge : LocalL1 D E (mark ∘ Λ)

namespace BinaryLimit

theorem fixed (D : SmoothInitialData M) (hE : MeasurableSet E) :
    BinaryLimit D E (fun _ => E) := by
  refine ⟨hE,fun _ => hE,?_⟩
  intro K hK
  simpa only [Function.comp_apply,mark,sub_self,abs_zero,integral_zero] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop : Filter ℕ)))

variable (h : BinaryLimit D E Λ)
include h

theorem subseq (hi : Tendsto i atTop atTop) : BinaryLimit D E (Λ ∘ i) :=
  ⟨h.measurable,fun _ => h.terms _,fun K hK => (h.converge _ hK).comp hi⟩

theorem compl : BinaryLimit D Eᶜ (fun n => (Λ n)ᶜ) := by
  refine ⟨h.measurable.compl,fun n => (h.terms n).compl,?_⟩
  intro K hK
  refine (h.converge _ hK).congr' (Eventually.of_forall (fun n => ?_))
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  by_cases he : x ∈ E <;> by_cases hn : x ∈ Λ n <;>
    simp [mark,he,hn]

theorem avoid [SigmaCompactSpace M] (hK : IsCompact K)
    (hp : p ∈ interior K) (hS : S ∈ 𝓝 p)
    (ha : ∀ᶠ n in atTop, ∀ y ∈ S, y ∉ phase D (Λ n)) : p ∉ phase D E := by
  intro hpe
  obtain ⟨U,hU,ho,hpU⟩ := mem_nhds_iff.mp (inter_mem hS (isOpen_interior.mem_nhds hp))
  have hu : U ∩ E ⊆ K := fun _ hx => interior_subset (hU hx.1).2
  have hn := ENNReal.toReal_pos (hpe U (ho.mem_nhds hpU)).ne'
    ((measure_mono hu).trans_lt (D.volume_compact_lt_top hK)).ne
  obtain ⟨n,ha',hl⟩ := (ha.and ((h.converge _ hK).eventually (gt_mem_nhds hn))).exists
  have hc : IntegrableOn (fun _ => (1:ℝ)) K D.volume :=
    integrableOn_const (D.volume_compact_lt_top hK).ne
  have hi : IntegrableOn (miss E (mark (Λ n))) K D.volume :=
    ((hc.indicator (h.terms n)).sub (hc.indicator h.measurable)).abs
  have he : ∫ x in U ∩ E, miss E (mark (Λ n)) x ∂D.volume =
      ∫ _x in U ∩ E, (1:ℝ) ∂D.volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (ho.measurableSet.inter h.measurable),
      ae_restrict_of_ae (ae_phase D (h.terms n))] with x hx he
    have hn' : x ∉ Λ n := mt he (ha' _ (hU hx.1).1)
    simp [miss,mark,hx.2,hn']
  rw [setIntegral_const,smul_eq_mul,mul_one] at he
  have hm := setIntegral_mono_set hi (Eventually.of_forall (fun _ => abs_nonneg _))
    (show U ∩ E ≤ᵐ[D.volume] K from Eventually.of_forall fun _ h => hu h)
  exact (he.ge.trans hm).not_gt hl

end BinaryLimit

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
