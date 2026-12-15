import JSPPenrose.AMOuterMinNormal
import JSPPenrose.AMOuterMinSides

/-! Smoothness of every interior essential interface point and incidence under local L¹ convergence. -/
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
variable {x : SpatialPoint} {r R s σ : ℝ} {Λ : ℕ → Set M}
    {ρ : ℕ → ℝ} {e : SpatialIndex} {G : Seq} {a₀ : Field}

namespace RegularInterface
variable (h : RegularInterface D E p f)
include h

theorem level : ∀ᶠ z in 𝓝 p, z ∈ surface D E ↔ f z = 0 := by
  filter_upwards [h.sides] with z hz
  rw [surface,mem_inter_iff,hz.1,hz.2,le_antisymm_iff]

theorem mem : p ∈ surface D E := h.level.self_of_nhds.mpr h.zero

theorem representative [SigmaCompactSpace M] (hE : MeasurableSet E) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ᵐ x ∂D.volume.restrict U, x ∈ E ↔ f x ≤ 0 := by
  obtain ⟨V,hV,h₀⟩ := h.negligible
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (inter_mem hV h.sides)
  have hn : ∀ᵐ x ∂D.volume, x ∉ V ∩ surface D E := by
    simp only [ae_iff,not_not]
    exact h₀
  refine ⟨U,ho.mem_nhds hp,ho,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hn,
    ae_restrict_of_ae (ae_binary D hE)] with z hz hn hb
  rw [← (hU hz).2.1]
  exact ⟨hb.1,fun h => Classical.byContradiction fun he => hn ⟨(hU hz).1,h,hb.2 he⟩⟩

end RegularInterface

variable [SigmaCompactSpace M]

theorem Facing.regular (h : Facing D c x Λ ρ G a₀ e σ R s)
    (d : Domain D K c x r) (hl : BinaryLimit D E Λ) :
    ∃ f : M → ℝ, RegularInterface D E (c.chart.symm x) f ∧
      ∀ᶠ y in 𝓝 x, f (c.chart.symm y) = σ * a₀ y := by
  obtain ⟨Z,i,Q⟩ := h.panel
  obtain ⟨f,hf,hr,he⟩ := coordinate_normal D d.center Q.smooth Q.direction h.sign
  have hh := h.sides d hl
  have hx := d.center
  have he' : ∀ᶠ y in 𝓝 x, f (c.chart.symm y) = σ * a₀ y := by
    filter_upwards [c.chart.open_target.mem_nhds hx,(c.chart.continuousAt_symm hx).eventually he]
      with y hy hy' using by rwa [hy',c.chart.right_inv hy]
  have hz : f (c.chart.symm x) = 0 := by rw [he'.self_of_nhds,Q.zero,mul_zero]
  have h₀ : ∀ᶠ y in 𝓝 x, c.chart.symm y ∈ surface D E → a₀ y = 0 := by
    filter_upwards [hh] with y hy hs
    have hn := le_antisymm (hy.1.mp hs.1) (hy.2.mp hs.2)
    exact (mul_eq_zero.mp hn).resolve_left (by
      intro h₀
      have hs := h.sign
      rw [h₀,abs_zero] at hs
      exact zero_ne_one hs)
  refine ⟨f,⟨hf,hz,hr,?_,graph_null d Q.vertical h₀⟩,he'⟩
  have ht := c.chart.map_target hx
  have hc : Tendsto c.chart (𝓝 (c.chart.symm x)) (𝓝 x) := by
    simpa only [c.chart.right_inv hx] using (c.chart.continuousAt ht).tendsto
  filter_upwards [he,c.chart.open_source.mem_nhds ht,hc.eventually hh] with y hey hy hh'
  rw [c.chart.left_inv hy] at hh'
  rwa [hey]

theorem BinaryLimit.interface (hl : BinaryLimit D E Λ) (hΛ : ∀ n, Optimal D (Λ n))
    (hp : (𝓡∂ 3).IsInteriorPoint p) {q : ℕ → M}
    (hq : Tendsto q atTop (𝓝 p)) (hb : ∀ᶠ n in atTop, q n ∈ surface D (Λ n)) :
    ∃ f : M → ℝ, RegularInterface D E p f := by
  obtain ⟨K,c,x,r,hx,d,A,_,m,hm,H⟩ := domain_at D hp
  subst p
  have ht := c.chart.map_target d.center
  have hc : Tendsto (c.chart ∘ q) atTop (𝓝 x) := by
    simpa only [c.chart.right_inv d.center] using (c.chart.continuousAt ht).tendsto.comp hq
  have hb' : ∀ᶠ n in atTop, c.chart.symm ((c.chart ∘ q) n) ∈ surface D (Λ n) := by
    filter_upwards [hq.eventually (c.chart.open_source.mem_nhds ht),hb] with n hn hb
    rwa [Function.comp_apply,c.chart.left_inv hn]
  obtain ⟨i,hi,_,_,_,_,_,_,_,_,h⟩ := d.facing H hm hΛ (τ:=fun _ => 1) (fun _ => one_pos) hc hb'
  obtain ⟨f,hf,_⟩ := h.regular d (hl.subseq hi.tendsto_atTop)
  exact ⟨f,hf⟩

theorem Optimal.interface (h : Optimal D E) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hs : p ∈ surface D E) : ∃ f : M → ℝ, RegularInterface D E p f :=
  (BinaryLimit.fixed D h.1).interface (fun _ => h) hp
    (q:=fun _ => p) tendsto_const_nhds (Eventually.of_forall fun _ => hs)

theorem Optimal.local_defining (h : Optimal D E) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hs : p ∈ surface D E) : ∃ f : M → ℝ, C∞ f ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧ f p = 0 ∧
      ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ᵐ x ∂D.volume.restrict U, x ∈ E ↔ f x ≤ 0 := by
  obtain ⟨f,hf⟩ := h.interface hp hs
  exact ⟨f,hf.smooth,hf.regular,hf.zero,hf.representative h.1⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
