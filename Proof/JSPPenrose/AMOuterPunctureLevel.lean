import JSPPenrose.AMOuterPunctureChart

/-! All sufficiently small positive levels lie in the centered chart and are connected spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

variable (B : Seed d c g)
include B

theorem Seed.localize {P : X → Prop} (h : ∀ᶠ p in 𝓝 (c.chart.symm 0), P p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p, g p = a → P p := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp h
  let K := tsupport (fun p => 1-g p) ∩ Uᶜ
  have hk : IsCompact K := B.support.inter_right ho.isClosed_compl
  have hm : ∃ δ > (0:ℝ), ∀ p ∈ K, δ ≤ g p := by
    rcases K.eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨p,hp,hh⟩ := hk.exists_isMinOn he B.smooth.continuous.continuousOn
    have hg : 0 < g p := lt_of_le_of_ne (B.unit p).1 fun h => hp.2 ((B.unique p h.symm).symm ▸ hu)
    exact ⟨g p,hg,fun _ h => hh h⟩
  obtain ⟨δ,hδ,hm⟩ := hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with a ha hb
  intro p hp
  apply hU
  by_contra hn
  have hk' : p ∈ K := ⟨subset_closure (show (1:ℝ)-g p ≠ 0 from sub_ne_zero.mpr
    (by rw [hp]; exact hb.ne')),hn⟩
  exact ha.not_ge ((hm p hk').trans_eq hp)

theorem Seed.lift {P : X → Prop} (h : ∀ᶠ x in 𝓝 (0:V), P (c.chart.symm x)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p, g p = a → P p := by
  apply B.localize
  have hs := c.chart.map_target B.center
  have hc : Tendsto c.chart (𝓝 (c.chart.symm 0)) (𝓝 0) := by
    simpa [c.chart.right_inv B.center] using (c.chart.continuousAt hs).tendsto
  filter_upwards [hc.eventually h,c.chart.open_source.eventually_mem hs] with p hp hs
  rwa [c.chart.left_inv hs] at hp

theorem Seed.level_connected :
    ∀ᶠ a : ℝ in 𝓝[>] 0, IsConnected {p | g p = a} := by
  have hl : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p, g p = a → ∃ x : V,
      c.chart.symm x = p ∧ g p = ‖x‖^2 := by
    apply B.lift
    exact B.radius.mono fun x hx => ⟨x,rfl,hx⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((c.chart.open_target.eventually_mem B.center).and B.radius)
  filter_upwards [hl,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<δ^2 by positivity))]
      with a ha ha₀ haδ
  have ha' : 0 < a := ha₀
  have hs : ∀ x ∈ sphere (0:V) (Real.sqrt a),
      x ∈ c.chart.target ∧ g (c.chart.symm x) = a := by
    intro x hx
    have hn : ‖x‖ = Real.sqrt a := by simpa using hx
    have ht : x ∈ ball (0:V) δ := by
      simpa [hn] using (Real.sqrt_lt' hδ).mpr (show a < δ^2 from haδ)
    obtain ⟨h₁,h₂⟩ := hb ht
    exact ⟨h₁,by rw [h₂,hn,Real.sq_sqrt ha'.le]⟩
  have he : c.chart.symm '' sphere (0:V) (Real.sqrt a) = {p | g p = a} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hs x hx).2
    intro hp
    obtain ⟨x,hx,he⟩ := ha p hp
    refine ⟨x,?_,hx⟩
    rw [← show g p = a from hp,he,Real.sqrt_sq (norm_nonneg _)]
    simp
  rw [← he]
  exact (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by norm_num [SpatialPoint])) (0:V) (Real.sqrt_nonneg _)).image _
    (c.chart.continuousOn_symm.mono (fun x h => (hs x h).1))

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
