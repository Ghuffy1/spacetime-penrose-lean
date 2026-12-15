import JSPPenrose.BrayHalfFlow

/-! The quantitative finite-flow approximation implies the sharp area inequality.
It suffices to construct flows for unboundedly many meshes and each fixed final scale. -/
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

local instance BrayHalfApproxMeas : MeasurableSpace M := borel M
local instance BrayHalfApproxBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {a E E' δ d ε : ℝ} {n : ℕ} {u v : ℕ → M → ℝ} {B C : ℕ → ℝ}
  {S : ClosedSurface M}

theorem path_near [SigmaCompactSpace M]
    (h : EndOfHalf Ω c) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ho : IsOpen Ω) (hne : ∃ f, Transition Ω f)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ B C u v, DiscreteFlow D Ω c E a n B C u v →
      area D Ω (fun _ => 1) ≤ area D Ω (u n) + δ := by
  obtain ⟨f,hf⟩ := hne
  obtain ⟨Y,_,hY⟩ := missing h hi hq hg ((cost D (fun _ => 1) f + 1)/a^4)
  obtain ⟨ε,hε,hsmall⟩ := small_error ha.1 hδ Y (4*Real.pi*(E/2 + E/2 / a^2))
  filter_upwards [hsmall,eventually_gt_atTop 0] with n hsmall' hn
  intro B C u v hp
  have hmesh := mesh_pos ha.2 hn
  have hA := hp.toAreaPath.area_estimate hi ho ha.1 hmesh.le hf hY hε
  exact hA.trans (add_le_add_right ((mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (hp.terminal_charge hn)
      (inv_nonneg.mpr hε.le)) _)
    (show 0 ≤ 4*mesh a n/a^4 by positivity)).trans hsmall'.le) _)

theorem finite_end_tests
    (h : MinimalHalf D Ω S c b E)
    (hall : ∀ a ∈ Ioo (0:ℝ) 1,
      ∃ᶠ n : ℕ in atTop, ∃ B C u v, DiscreteFlow D Ω c E' a n B C u v)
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
  have hnear := path_near he hgeom.interior hΩ.isOpen hne hgeom.positive_rate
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

theorem finite_bound
    (h : MinimalHalf D Ω S c b E)
    (hall : ∀ E' > E, ∀ a ∈ Ioo (0:ℝ) 1,
      ∃ᶠ n : ℕ in atTop, ∃ B C u v, DiscreteFlow D Ω c E' a n B C u v) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  apply ge_of_tendsto (show Tendsto (fun y => y) (𝓝[>] E) (𝓝 E) from
    tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with E' hE'
  exact terminal (fun _ hd => finite_end_tests h (hall E' hE') hd)
end Diffuse

end JSPPenrose.BrayHalf

