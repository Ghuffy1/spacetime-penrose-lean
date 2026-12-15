import JSPPenrose.AMOuterMinFacing
import JSPPenrose.AMOuterMinBinary

/-! Passing the strict sides to the local L¹ limit, then recovering the closed phases. -/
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

open Curvature Curvature.Pinning
variable {x y : SpatialPoint} {r R s σ : ℝ} {Λ : ℕ → Set M}
    {ρ : ℕ → ℝ} {e : SpatialIndex} {G : Seq} {a₀ : Field}

namespace Facing
variable (h : Facing D c x Λ ρ G a₀ e σ R s)
include h

theorem flip : Facing D c x (fun n => (Λ n)ᶜ) ρ G a₀ e (-σ) R s := by
  refine ⟨h.panel,h.small,by rw [abs_neg,h.sign],h.positive,h.decay,?_,?_⟩
  · filter_upwards [h.apart] with n hn y hy
    rw [compl_compl,neg_mul]
    exact ⟨fun h => (hn y hy).2 (by linarith only [h]),fun h => (hn y hy).1 (by linarith only [h])⟩
  obtain ⟨b,hb,hh⟩ := h.encloses
  refine ⟨b,hb,?_⟩
  filter_upwards [hh] with n hn y hy hs
  rw [surface,compl_compl] at hs
  exact hn y hy ⟨hs.2,hs.1⟩

variable [SigmaCompactSpace M]

theorem outside (d : Domain D K c x r) (hl : BinaryLimit D E Λ)
    (hy : y ∈ ball x r) (hy' : y ∈ ball x s) (hy'' : y ∈ ball x R)
    (hc : ContinuousAt a₀ y) (ha : 0 < σ * a₀ y) : c.chart.symm y ∉ phase D E := by
  obtain ⟨Z,i,Q⟩ := h.panel
  let δ := σ * a₀ y / 4
  have hd : 0 < δ := by unfold δ; positivity
  have hy₀ := d.chart (ball_subset_closedBall hy)
  let W := {z | 2*δ < σ * a₀ z} ∩ ball x s ∩ ball x R
  have hw : W ∈ 𝓝 y := by
    refine inter_mem (inter_mem ?_ (isOpen_ball.mem_nhds hy')) (isOpen_ball.mem_nhds hy'')
    exact (hc.const_mul σ).eventually (lt_mem_nhds (show 2*δ < σ*a₀ y by
      unfold δ; linarith only [ha]))
  apply hl.avoid d.compact (d.core y (ball_subset_closedBall hy))
    (c.chart.symm.image_mem_nhds hy₀ hw)
  filter_upwards [h.apart,Metric.tendstoUniformlyOn_iff.mp Q.limit δ hd,
    h.decay.eventually (gt_mem_nhds (show 0 < δ/105 by positivity))] with n hn hu ht
  rintro _ ⟨z,hz,rfl⟩
  apply (hn z hz.1.2).1
  have hd' : |σ * a₀ z - σ * G n z| < δ := by
    rw [← mul_sub,abs_mul,h.sign,one_mul,← Real.dist_eq]
    exact hu z (ball_subset_closedBall hz.2)
  have ht' : ρ n < δ/105 := ht
  have hz' : 2*δ < σ * a₀ z := hz.1.1
  linarith only [hz',ht',(abs_lt.mp hd').2]

theorem one_side (d : Domain D K c x r) (hl : BinaryLimit D E Λ) :
    ∀ᶠ y in 𝓝 x, c.chart.symm y ∈ phase D E ↔ σ * a₀ y ≤ 0 := by
  obtain ⟨Z,i,Q⟩ := h.panel
  have he : ∀ᶠ y in 𝓝 x, y ∈ ball x r ∧ y ∈ ball x s ∧ y ∈ ball x R ∧
      ContinuousAt a₀ y := by
    filter_upwards [ball_mem_nhds x d.pos,ball_mem_nhds x h.small,ball_mem_nhds x Q.pos,
      Q.smooth] with y hy hs hR hu using ⟨hy,hs,hR,hu.continuousAt⟩
  filter_upwards [he.eventually_nhds] with y hy
  obtain ⟨hr,hs,hR,hc⟩ := hy.self_of_nhds
  refine ⟨fun h' => le_of_not_gt (fun ha => h.outside d hl hr hs hR hc ha h'),?_⟩
  intro ha
  by_contra hn
  let L := fun t : ℝ => y + (σ*t) • spatialDirection e
  have ht : Tendsto L (𝓝[<] 0) (𝓝 y) := by
    have hc : Continuous L := by unfold L; fun_prop
    simpa only [L,mul_zero,zero_smul,add_zero] using (hc.continuousWithinAt
      (x:=(0:ℝ)) (s:=Iio 0)).tendsto
  have hu := (c.chart.continuousAt_symm (d.chart (ball_subset_closedBall hr))).tendsto.comp ht
  obtain ⟨t,ht',⟨hr',hs',hR',hc'⟩,hh⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and
    ((ht.eventually hy).and (hu.eventually ((phase_closed D E).isOpen_compl.mem_nhds hn)))).exists
  have ht'' : t < 0 := ht'
  have hb : 0 < -σ * a₀ (L t) := by
    unfold L
    rw [neg_mul,Q.vertical,mul_add,← mul_assoc,← sq,← sq_abs,h.sign,one_pow,one_mul]
    linarith only [ha,ht'']
  exact h.flip.outside d hl.compl hr' hs' hR' hc' hb ((phase_or D hl.measurable _).resolve_left hh)

theorem sides (d : Domain D K c x r) (hl : BinaryLimit D E Λ) :
    ∀ᶠ y in 𝓝 x, (c.chart.symm y ∈ phase D E ↔ σ * a₀ y ≤ 0) ∧
      (c.chart.symm y ∈ phase D Eᶜ ↔ 0 ≤ σ * a₀ y) := by
  filter_upwards [h.one_side d hl,h.flip.one_side d hl.compl] with y hy hz
  exact ⟨hy,by simpa only [neg_mul,neg_nonpos] using hz⟩

end Facing

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
