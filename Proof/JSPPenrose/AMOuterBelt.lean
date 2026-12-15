import JSPPenrose.AMOuterBarrierPair

/-! Pinned steep strips with quantitatively negligible viscosity to any prescribed finite order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}

open JSPPenrose.AMOuter.Gradient SmoothInitialData
variable {F : M → ℝ} {s T A B U V : Set M} {N a L ε δ z : ℝ} {k : ℕ}

structure Belt (D : SmoothInitialData M) (T : Set M) (u F : M → ℝ)
    (ν m z a L ε δ : ℝ) (k : ℕ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u
  mass : 0 < m
  small : m ≤ δ
  visc : 0 < ν
  visc5 : ν ≤ m ^ 5
  high : ∀ p ∈ T, ν * D.jangWeight u p ^ k ≤ δ
  visc3 : ∀ p ∈ T, ν * D.jangWeight u p ^ 3 ≤ 1
  close : ∀ v : ℝ, |v - z| ≤ 4 → |m * v - a| ≤ ε
  steep : Steep D u T L z
  regular : ∀ p ∈ T, |u p - z| ≤ 4 → mvfderiv (I:=𝓡∂ 3) u p ≠ 0
  equation : ∀ p ∈ T, F p = 0 →
    D.regularizedJang D.secondFundamentalForm m u p + ν * D.laplacian u p = 0
  expansion : ∀ p ∈ T, |u p - z| ≤ 4 →
    |D.levelMeanCurvature u p - D.levelTensorTrace u p - 2 * F p - m * u p| ≤ ε

theorem Strip.belt (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F)
    (hv : Viscous (shifted D hF) s N u ν m)
    (h : Strip (shifted D hF) u ν m T L a ε z) (ht : T ⊆ s)
    (hsmall : m ≤ δ) (h5 : ν ≤ m ^ 5)
    (hk : ∀ p ∈ T, ν * (shifted D hF).jangWeight u p ^ k ≤ δ) :
    Belt D T u F ν m z a L ε δ k := by
  refine ⟨hv.reg,hv.cap,hsmall,hv.visc,h5,hk,h.viscosity,h.close,h.steep,h.reg,?_,?_⟩
  · intro p hp hf
    have he := hv.eqn p (ht hp)
    rw [regularizedJang,shifted_jang,hf,mul_zero,add_zero] at he
    exact he
  · intro p hp hz
    have he := h.expansion p hp hz
    rw [shifted_level D hF (h.reg p hp hz),← sub_sub] at he
    exact he

variable [T2Space M] [SigmaCompactSpace M]

theorem pinned_belt (D : SmoothInitialData M) (e : AsymptoticEnd M)
    (hs : IsCompact s) (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s)
    (hA : IsCompact A) (hB : IsCompact B)
    (hU : IsOpen U) (hV : IsOpen V) (ha : A ⊆ U ∩ interior T) (hb : B ⊆ V ∩ interior T)
    (hd : Disjoint U V) (a L : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (k : ℕ) :
    ∃ (u F : M → ℝ) (ν m z : ℝ), Belt D T u F ν m z a L ε δ k ∧
      (∀ p ∈ A, m * u p ≤ -1) ∧ (∀ p ∈ B, 1 ≤ m * u p) ∧
      (∀ p ∉ V, 0 ≤ F p) ∧ (∀ p ∉ U, F p ≤ 0) := by
  obtain ⟨F,hF,hpos,hneg,r,hr,H⟩ := separating_force D hi hT ht hA hB hU hV ha hb hd
  let D' := shifted D hF
  obtain ⟨N,hN,hsol⟩ := compact_solutions D' e hs hi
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
