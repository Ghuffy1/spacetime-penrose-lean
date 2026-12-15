import JSPPenrose.BrayHalfVariational

/-! From a finite smooth sequence to the Euclidean terminal tests.
No regularity, even of limits of the evolving trapped regions, is required here. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfMinFlowMeas : MeasurableSpace M := borel M
local instance BrayHalfMinFlowBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


structure VariationalFlow (D : SmoothInitialData M) (Ω : Set M) (c : SmoothCoordinateChart M)
    (E a : ℝ) (n : ℕ) (B C : ℕ → ℝ) (u v : ℕ → M → ℝ) : Prop
    extends VariationalPath D Ω n a (mesh a n) u v where
  charges : DiscreteCharges E n (scaleAt a n) B C
  last : capacity (scaleAt a n n) (B n) (C n) ≤ mass E (scaleAt a n n) (B n)
  current : ∀ i ≤ n, charge D (v i) ≤ 4*Real.pi*C i
  limit : ∀ i < n, Tendsto (v i ∘ c.chart.symm) (cocompact SpatialPoint) (𝓝 1)
  grad : ∀ i < n, ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ (v i ∘ c.chart.symm) z‖ ≤ 1

namespace VariationalFlow

variable {a d ε E Y : ℝ} {n : ℕ} {B C : ℕ → ℝ} {u v : ℕ → M → ℝ}
  (h : VariationalFlow D Ω c E a n B C u v)

open DiscreteFlow

include h in
theorem majorize (R : ℝ) (z : SpatialPoint) :
    u n (c.chart.symm z) ≤ blend (scaleAt a n n) (weight (scaleAt a n))
      (profiles R c v (n:=n)) z := by
  let F := fun i => scaleAt a n i - u i (c.chart.symm z)
  have hsum : (∑ i : Fin n, (F i - F (i.val+1))) = u n (c.chart.symm z) - scaleAt a n n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)),Finset.sum_range_sub']
    simp [F,h.start,scaleAt_zero]
  rw [blend,← sub_le_iff_le_add',← hsum]
  apply Finset.sum_le_sum
  intro i _
  have hb := (padded_range (guard_range R z)
    (show (v i ∘ c.chart.symm) z ∈ Icc (0:ℝ) 1 from (h.cut _ i.isLt.le).bounds _)).2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (h.charges.positive_weight i).le)
  unfold F weight
  rw [h.update _ i.isLt,scaleAt_diff]
  dsimp only [comp_apply]
  linarith only [scaleAt_diff a n i]

include h in
theorem terminal_charge (hn : 0 < n) : charge D (v n) ≤ 4*Real.pi*(E/2 + E/2 / a^2) :=
  (h.current n le_rfl).trans (mul_le_mul_of_nonneg_left
    (last_coefficient h.charges h.last hn) (by positivity))

variable [SigmaCompactSpace M]

include h in
theorem profile_family (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hR : 0 < R) (hd : 0 ≤ d) (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (hε : 0 < ε) : ∃ L : Fin n → ℝ≥0, ∀ i, Potential
      (adjusted ((1+ε)*d) (padCost R ε) C i) (L i) (profiles R c v i) := by
  choose L hL using fun i : Fin n => potential_on_end hi ho hR hd hg
    (h.cut _ i.isLt.le) (h.sign _ i.isLt.le) (h.limit _ i.isLt)
    (h.grad _ i.isLt) (h.current _ i.isLt.le) hε
  exact ⟨L,hL⟩

omit [SigmaCompactSpace M] in
include h in
theorem sphere_bound (he : EndOfHalf Ω c)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ha : 0 < a) (hR : 0 < R) (hd : 0 < d)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (ho : chartOuterTail c R ⊆ Ω)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R)
    {P : Fin n → ℝ} {L : Fin n → ℝ≥0} (hp : profiles R c v ∈ family P L) :
    ∀ r > R, area D Ω (u n) ≤ d * coordinateSphereIntegral r
      (fun z => (blend (scaleAt a n n) (weight (scaleAt a n)) (profiles R c v (n:=n)) z)^4) := by
  refine sphere_test he hi hd hR hg ho hout (h.cont _ le_rfl)
    ((blend_continuous hp _ _).pow 4) (fun z => ?_) (fun z _ => ?_)
  · have hb := h.charges.blend_range hp z
    exact ⟨pow_nonneg hb.1 _,pow_le_one₀ hb.1 hb.2⟩
  exact pow_le_pow_left₀ (ha.le.trans (h.range n le_rfl _).1) (h.majorize R z) _

end VariationalFlow

variable {a E E' δ d ε : ℝ} {n : ℕ} {u v : ℕ → M → ℝ} {B C : ℕ → ℝ}
  {S : ClosedSurface M}

theorem variational_near [SigmaCompactSpace M]
    (h : EndOfHalf Ω c) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ho : IsOpen Ω) (hne : ∃ f, Transition Ω f)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ B C u v, VariationalFlow D Ω c E a n B C u v →
      area D Ω (fun _ => 1) ≤ area D Ω (u n) + δ := by
  obtain ⟨f,hf⟩ := hne
  obtain ⟨Y,_,hY⟩ := missing h hi hq hg ((cost D (fun _ => 1) f + 1)/a^4)
  obtain ⟨ε,hε,hsmall⟩ := small_error ha.1 hδ Y (2*(4*Real.pi*(E/2 + E/2 / a^2))+4)
  filter_upwards [hsmall,eventually_gt_atTop 0] with n hsmall' hn
  intro B C u v hp
  have hmesh := mesh_pos ha.2 hn
  have hA := hp.toVariationalPath.area_estimate hi ho ha.1 hmesh.le hf hY hε hn
  exact hA.trans (add_le_add_right ((mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (hp.terminal_charge hn) (by norm_num)) _)
      (inv_nonneg.mpr hε.le)) _)
    (show 0 ≤ 4*mesh a n/a^4 by positivity)).trans hsmall'.le) _)

theorem variational_end_tests
    (h : MinimalHalf D Ω S c b E)
    (hall : ∀ a ∈ Ioo (0:ℝ) 1,
      ∃ᶠ n : ℕ in atTop, ∃ B C u v, VariationalFlow D Ω c E' a n B C u v)
    (hd : 1 < d) : ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ EndTests (halfArea D Ω) E' d K R := by
  obtain ⟨_,_,_,_,hgeom⟩ := h.geometry
  let : SigmaCompactSpace M := sigma hgeom
  obtain ⟨J,_,hΩ⟩ := h.symmetry
  have he := of_minimal h
  obtain ⟨d₀,hd₀,hd'⟩ := exists_between hd
  have hd₀' := zero_lt_one.trans hd₀
  let η := (d-d₀)/d₀
  have hη : 0 < η := div_pos (sub_pos.mpr hd') hd₀'
  have hfactor : (1+η)*d₀ = d := by unfold η; field_simp; ring
  obtain ⟨R,hR,hg,ho,hout⟩ := distortion_tail he hgeom.positive_rate hgeom.first_decay hd₀
  refine ⟨padCost R η,R,padCost_nonneg R hη,hR,fun δ hδ => ?_⟩
  let a := min δ (1/2)
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨lt_min hδ (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  have hne := transition_exists (Ω:=Ω) (by rw [hΩ.boundary]; exact S.isCompact)
  have hnear := variational_near he hgeom.interior hΩ.isOpen hne hgeom.positive_rate
    hgeom.first_decay ha hδ E'
  obtain ⟨n,⟨B,C,u,v,hp⟩,hn,hN⟩ := ((hall a ha).and_eventually
    ((eventually_gt_atTop 0).and hnear)).exists
  have hA := (initial_bound h).trans (hN _ _ _ _ hp)
  obtain ⟨L,hL⟩ := hp.profile_family hgeom.interior hΩ.isOpen hR hd₀'.le hg hη
  rw [hfactor] at hL
  let P := DiscreteFlow.profiles R c v (n:=n)
  refine ⟨n,hn,scaleAt a n,B,C,hp.charges,(scaleAt_last a hn).le.trans
    (min_le_left _ _),L,P,hL,fun r hr => ?_⟩
  have hf : P ∈ family (adjusted d (padCost R η) C) L := fun i => (hL i).mem_band
  have hS := hp.sphere_bound he hgeom.interior ha.1 hR hd₀' hg ho hout hf r hr
  exact hA.trans (add_le_add_left (hS.trans (mul_le_mul_of_nonneg_right hd'.le
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)))) _)

theorem variational_bound
    (h : MinimalHalf D Ω S c b E)
    (hall : ∀ E' > E, ∀ a ∈ Ioo (0:ℝ) 1,
      ∃ᶠ n : ℕ in atTop, ∃ B C u v, VariationalFlow D Ω c E' a n B C u v) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  apply ge_of_tendsto (show Tendsto (fun y => y) (𝓝[>] E) (𝓝 E) from
    tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with E' hE'
  exact terminal (fun _ hd => variational_end_tests h (hall E' hE') hd)
end Diffuse

end JSPPenrose.BrayHalf

