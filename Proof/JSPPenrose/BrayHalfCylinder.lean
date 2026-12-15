import JSPPenrose.BrayHalfRectangleCut

/-! A cylinder crossing a closed separating set carries no bounded real lift of its
angular coordinate on that set. No regularity of the crossing set is required. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rectangle

open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false


theorem no_bounded_lift {M : Type*} [TopologicalSpace M] {K : Set M}
    {γ : Plane → M} {F : M → ℝ} {C : ℝ}
    (hc : IsClosed K) (hγ : Continuous γ)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ K) (h₁ : ∀ x : ℝ, γ (x,1) ∉ K)
    (hb : ∀ p ∈ frontier K, |F p| ≤ C)
    (he : ∀ p, γ p ∈ frontier K → ∀ᶠ y in 𝓝 p, γ y ∈ frontier K →
      y.1 - F (γ y) = p.1 - F (γ p)) : False := by
  classical
  let σ := fun p : Plane => ((2*p.1 - 1)*(C+1),p.2)
  have hσ : Continuous σ := by unfold σ; fun_prop
  let Z := (γ ∘ σ) ⁻¹' frontier K
  let w := fun x => (σ x).1 - F (γ (σ x))
  let f := fun x => K.indicator (fun _ => (1:ℝ)) (γ (σ x))
  have hz : IsClosed Z := isClosed_frontier.preimage (hγ.comp hσ)
  have hw (x) (hx : x ∈ Z) : ∀ᶠ y in 𝓝 x, y ∈ Z → w y = w x :=
    (hσ.tendsto x).eventually (he (σ x) hx)
  apply no_separation (f := f) (fun x => indicator_of_mem (h₀ _) _)
    (fun x => indicator_of_notMem (h₁ _) _)
    (closed_piece hz hw (fun t => t < 0)) (closed_piece hz hw (fun t => 0 ≤ t))
  · exact Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.2
  · rintro p ⟨hp,h⟩ h₁
    have h₂ := (abs_le.mp (hb (γ (σ p)) hp)).2
    change (2*p.1 - 1)*(C+1) - F (γ (σ p)) < 0 at h
    rw [h₁] at h
    linarith only [h₂,h]
  · rintro p ⟨hp,h⟩ h₀
    have h₂ := (abs_le.mp (hb (γ (σ p)) hp)).1
    change 0 ≤ (2*p.1 - 1)*(C+1) - F (γ (σ p)) at h
    rw [h₀] at h
    linarith only [h₂,h]
  intro p
  by_cases hp : p ∈ Z
  · exact (lt_or_ge (w p) 0).imp (fun h => ⟨hp,h⟩) (fun h => Or.inl ⟨hp,h⟩)
  right
  right
  by_cases h : γ (σ p) ∈ K
  · have hi : γ (σ p) ∈ interior K := by
      by_contra hn
      exact hp ⟨subset_closure h,hn⟩
    filter_upwards [((hγ.comp hσ).tendsto p).eventually (mem_interior_iff_mem_nhds.mp hi)]
      with x hx
    exact (indicator_of_mem hx _).trans (indicator_of_mem h (fun _ => (1:ℝ))).symm
  filter_upwards [((hγ.comp hσ).tendsto p).eventually (hc.isOpen_compl.mem_nhds h)]
    with x hx
  exact (indicator_of_notMem hx _).trans (indicator_of_notMem h _).symm

end JSPPenrose.BrayHalf.Rectangle
