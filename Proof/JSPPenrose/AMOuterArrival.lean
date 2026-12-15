import JSPPenrose.AMOuterPlates

/-! Converting eventual intersection of an exhausting family into accumulation sequences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

theorem frontier_point {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hc : IsPreconnected U) (h₁ : (U ∩ D).Nonempty) (h₂ : (U ∩ Dᶜ).Nonempty) :
    (U ∩ frontier D).Nonempty := by
  by_contra hh
  have hn : ∀ x ∈ U, x ∈ D → x ∈ interior D := by
    intro x hx hd
    by_contra h
    exact hh ⟨x,hx,subset_closure hd,h⟩
  have ho : ∀ x ∈ U, x ∉ D → x ∉ closure D := by
    intro x hx hd h
    exact hh ⟨x,hx,h,fun hy => hd (interior_subset hy)⟩
  obtain ⟨x,hx,hd⟩ := h₁
  obtain ⟨y,hy,he⟩ := h₂
  obtain ⟨z,_,hz,hz'⟩ := hc (interior D) (closure D)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun z hz => by
      by_cases h : z ∈ D
      · exact Or.inl (hn _ hz h)
      · exact Or.inr (ho _ hz h)) ⟨x,hx,hn _ hx hd⟩ ⟨y,hy,ho _ hy he⟩
  exact hz' (subset_closure (interior_subset hz))

theorem accumulates_of_hits
    (h : ∀ᶠ z in 𝓝 p, z ∈ frontier E → ∀ V ∈ 𝓝 z,
      ∀ᶠ n in atTop, (B n ∩ V).Nonempty) : Accumulates B E p := by
  intro Z hZ hp t ht
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hh (k : ℕ) : ∃ n ≥ k, ∃ z, z ∈ B (t n) ∩ Z ∧ dist z p < r k := by
    obtain ⟨y,⟨hy,h'⟩,hy'⟩ := (mem_closure_iff_frequently.mp hp).and_eventually
      (h.and (ball_mem_nhds p (hr k))) |>.exists
    have hf := (ht.eventually (hy'.1 h' (Z ∩ ball p (r k))
      (inter_mem (hZ.mem_nhds hy) (isOpen_ball.mem_nhds hy'.2)))).and (eventually_ge_atTop k)
    obtain ⟨n,⟨z,hz,hz',hz''⟩,hn⟩ := hf.exists
    exact ⟨n,hn,z,⟨hz,hz'⟩,hz''⟩
  choose i hi x hx hd using hh
  exact ⟨i,tendsto_atTop_mono hi tendsto_id,x,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat),hx⟩

end Sheets

end JSPPenrose.AMOuter.Curvature
