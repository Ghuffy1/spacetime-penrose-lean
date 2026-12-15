import JSPPenrose.AMOuterSigmaSmooth
import JSPPenrose.AMOuterBelt

/-! Pinned regular strips on sigma-compact manifolds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable [T2Space M] [SigmaCompactSpace M] {s T A B U V : Set M}
    {ε δ : ℝ}

open JSPPenrose.AMOuter.Gradient SmoothInitialData
theorem compact_solutions_sigma (D : SmoothInitialData M)
    (hs : IsCompact s) (hi : s ⊆ (𝓡∂ 3).interior M) :
    ∃ N ≥ (0 : ℝ), ∀ ν m : ℝ, 0 < ν → 0 < m → ∃ u, Viscous D s N u ν m := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  obtain ⟨t,ht,hst,hti⟩ := exists_compact_between hs ho hi
  obtain ⟨N,hN,H⟩ := ManifoldMixedGraph.IntrinsicH1.sigma_interior_viscous_solutions D
    (isOpen_interior (s:=t)) (ht.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset ht.isClosed)) (interior_subset.trans hti)
  refine ⟨N,hN,?_⟩
  intro ν m hν hm
  obtain ⟨v,hv,hb,he⟩ := H ν m hν hm
  obtain ⟨u,hu,_,U,hU,hsU,_,huv⟩ :=
    exists_compact_smooth_scalar_localization s (interior t) hs isOpen_interior hst v hv
  refine ⟨u,hm,hν,hu,?_,?_⟩
  · intro p hp
    rw [huv (hsU hp), abs_mul, abs_of_pos hm, mul_comm]
    exact (le_div_iff₀ hm).mp (hb p (hst hp))
  · intro p hp
    have hh : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 v p :=
      ((hv p (hst hp)).contMDiffAt (isOpen_interior.mem_nhds (hst hp))).of_le (by simp)
    have h : u =ᶠ[𝓝 p] v := by
      filter_upwards [hU.mem_nhds (hsU hp)] with z hz using huv hz
    simpa only [regularizedJang, jangTensorTrace, jangMeanCurvature, jangWeight,
      D.gradient_eq_of_eventuallyEq h, D.hessianTensor_eq_of_eventuallyEq h hh,
      D.laplacian_eq_of_eventuallyEq h hh, h.self_of_nhds] using he p (hst hp)

theorem pinned_belt_sigma (D : SmoothInitialData M)
    (hs : IsCompact s) (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s)
    (hA : IsCompact A) (hB : IsCompact B)
    (hU : IsOpen U) (hV : IsOpen V) (ha : A ⊆ U ∩ interior T) (hb : B ⊆ V ∩ interior T)
    (hd : Disjoint U V) (a L : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (k : ℕ) :
    ∃ (u F : M → ℝ) (ν m z : ℝ), Belt D T u F ν m z a L ε δ k ∧
      (∀ p ∈ A, m * u p ≤ -1) ∧ (∀ p ∈ B, 1 ≤ m * u p) ∧
      (∀ p ∉ V, 0 ≤ F p) ∧ (∀ p ∉ U, F p ≤ 0) := by
  obtain ⟨F,hF,hpos,hneg,r,hr,H⟩ := separating_force D hi hT ht hA hB hU hV ha hb hd
  let D' := shifted D hF
  obtain ⟨N,hN,hsol⟩ := compact_solutions_sigma D' hs hi
  obtain ⟨R,hR,hh⟩ := interior_gradient D' hT isOpen_interior ht
    (fun x hx => hi (interior_subset hx)) N
  obtain ⟨d,hd',hs'⟩ := steep_strip D' N hi hT ht L a hε
  let m := min 1 (min r (min d δ))
  have hm : 0 < m := by unfold m; positivity
  let ν := min (m ^ 5) (δ / (R / m) ^ k)
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨u,h⟩ := hsol ν m hν hm
  have hl : m ≤ 1 ∧ m ≤ r ∧ m ≤ d ∧ m ≤ δ := by
    have h1 : m ≤ min r (min d δ) := min_le_right _ _
    have h2 := le_min_iff.mp h1
    exact ⟨min_le_left _ _,h2.1,le_min_iff.mp h2.2⟩
  have h5 : ν ≤ m ^ 5 := min_le_left _ _
  obtain ⟨z,hstrip⟩ := hs' u ν m h h5 hl.2.2.1
  obtain ⟨hu,hv⟩ := H u ν m N h hl.2.1 hstrip.viscosity
  refine ⟨u,F,ν,m,z,Strip.belt hF h hstrip (ht.trans interior_subset) hl.2.2.2 h5 ?_,
    hu,hv,hpos,hneg⟩
  intro p hp
  have hw : D'.jangWeight u p ≤ R / m := by
    rw [le_div_iff₀ hm,mul_comm]
    exact hh u ν m hν.le hm hl.1 h.reg.contMDiffOn
      (fun x hx => h.bound x (interior_subset hx)) (fun x hx => h.eqn x (interior_subset hx)) p hp
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D'.jangWeight_pos u p).le hw k) hν.le).trans
  exact (le_div_iff₀ (by positivity : 0 < (R / m) ^ k)).mp (min_le_right _ _)

end JSPPenrose.AMOuter.Chart
