import JSPPenrose.JetRepresentative

/-! Regularity up to a convex boundary for compact order one weak linear systems. -/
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


variable {B : E → E →L[ℝ] F →L[ℝ] F} {a : E} (T : Transport B a)
  {f : E → F} {x y v : E} {t : ℝ}

variable {b : E → ℝ} {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S)
    {Ω : Set E} {c : F}
open scoped Instances

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [CompleteSpace F]

include A in
theorem weak_regularity (hB : ContDiff ℝ ∞ B) (hS : Equation B Ω S)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (ha : a ∈ closure Ω) :
    ∃ r > (0:ℝ), ∀ c : F, ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball a r ∩ Ω →
        S (fun y => g y • c) = ∫ y, g y * u y := by
  obtain ⟨D₀⟩ := short_transport hB a
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp ha D₀.r D₀.pos
  have hv : w-a ∈ ball (0:E) D₀.r := by
    rw [mem_ball_zero_iff,← dist_eq_norm,dist_comm]
    exact hw'
  have hn : (fun p : E × E => p.1+p.2) ⁻¹' Ω ∈ 𝓝 (a,w-a) :=
    (continuous_fst.add continuous_snd).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (show a+(w-a) ∈ Ω by simpa using hw))
  obtain ⟨r,hr,hy⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨b,hb,hbc,hbv,hi⟩ := bump_in (inter_mem (ball_mem_nhds (w-a) hr) (isOpen_ball.mem_nhds hv))
  refine ⟨min r D₀.r,lt_min hr D₀.pos, fun c =>
    ⟨density D₀ S b c,density_reg D₀ A hb c,?_⟩⟩
  intro g hg hk ht
  refine represent D₀ A hB hS hb hbc hi (fun v h => (hbv h).2) hg hk
    (fun x h => ball_subset_ball (min_le_right _ _) (ht h).1) ?_ c
  intro v h x hx s hs
  refine hc.add_smul_mem (ht hx).2 ?_ hs
  refine hy (show (x,v) ∈ ball (a,w-a) r from ?_)
  rw [mem_ball,Prod.dist_eq]
  exact max_lt ((mem_ball.mp (ht hx).1).trans_le (min_le_left _ _)) (mem_ball.mp (hbv h).1)

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
