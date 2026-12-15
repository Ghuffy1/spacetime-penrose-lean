module

public import ManifoldInteriorGradient
public import JSPPenrose.TensorActualSphereGradient
public import JSPPenrose.C1TensorActualSphereGradient

/-! Uniform intrinsic control up to both Dirichlet faces of a compact two-ended truncation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedAxisFreezing
open Set Filter Metric Manifold SmoothCoordinateChart FixedProfileJet OuterAtlas
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
private theorem outer_radius_of_not_interior (c b : SmoothCoordinateChart M) (R T : ℝ) (hR : 0<R)
    (hdis : Disjoint c.chart.source b.chart.source) (p : M) (hc : p∈c.chart.source)
    (hp : p∈twoEndTruncation c b R T) (hi : p∉interior (twoEndTruncation c b R T)) :
    ‖c.chart p‖=R := by
  let D := twoEndTruncation c b R T
  have hlocal (x : M) (hx : x∈c.chart.source) : x∈D ↔ ‖c.chart x‖≤R := by
    have he := Set.disjoint_left.mp hdis hx
    change ¬((x∈c.chart.source ∧ R<‖c.chart x‖) ∨ (x∈b.chart.source ∧ T<‖b.chart x‖)) ↔ _
    simp [hx,he]
  have him : c.chart.IsImage D (closedBall (0:SpatialPoint) R) := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (hlocal x hx).symm
  have hin := him.interior
  rw [interior_closedBall (0:SpatialPoint) hR.ne'] at hin
  apply le_antisymm ((hlocal p hc).mp hp)
  by_contra! hlt
  apply hi
  exact (hin hc).mp (by simpa only [mem_ball,dist_zero_right] using hlt)

theorem two_end_cut_faces (c b : SmoothCoordinateChart M) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hdis : Disjoint c.chart.source b.chart.source)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b R T)) :
    ∀ p ∈ twoEndTruncation c b R T, p ∈ interior (twoEndTruncation c b R T) ∨
      (p∈c.chart.source ∧ ‖c.chart p‖=R) ∨ (p∈b.chart.source ∧ ‖b.chart p‖=T) := by
  intro p hp
  by_cases hi : p∈interior (twoEndTruncation c b R T)
  · exact Or.inl hi
  by_cases ha : p∈c.chart.source
  · exact Or.inr (Or.inl ⟨ha,outer_radius_of_not_interior c b R T hR hdis p ha hp hi⟩)
  by_cases hb : p∈b.chart.source
  · rw [twoEndTruncation_comm c b R T] at hp hi
    exact Or.inr (Or.inr ⟨hb,outer_radius_of_not_interior b c T R hT hdis.symm p hb hp hi⟩)
  exact (hi (hcore (fun he => he.elim ha hb))).elim

/-- A family-uniform estimate on relative neighborhoods gives one constant on
the entire compact carrier, including its boundary. -/
theorem compact_family_bound {X : Type*} [TopologicalSpace X] {J : Type*}
    {D : Set X} (hc : IsCompact D) (Q : J → X → ℝ)
    (h : ∀ p ∈ D, ∃ N ∈ 𝓝[D] p, ∃ C ≥ (0:ℝ), ∀ j, ∀ q ∈ N, Q j q ≤ C) :
    ∃ C ≥ (0:ℝ), ∀ j, ∀ q ∈ D, Q j q ≤ C := by
  classical
  choose N hn B hB hlocal using fun x : D => h x.val x.property
  obtain ⟨cover,hs⟩ := hc.elim_nhdsWithin_subcover' (fun x hx => N ⟨x,hx⟩) (fun x hx => hn ⟨x,hx⟩)
  refine ⟨∑ x ∈ cover, B x,Finset.sum_nonneg (fun x _ => hB x),?_⟩
  intro j q hq
  rcases mem_iUnion₂.mp (hs hq) with ⟨x,hx,hqx⟩
  exact (hlocal x j q hqx).trans (Finset.single_le_sum (fun y _ => hB y) hx)

private structure ClosedTraceFamily (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) where
  tensorParameter : ℝ
  first : M → ℝ
  second : M → ℝ
  firstFactor : ℝ
  scalarParameter : ℝ
  interior_pair : C1InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter)
    scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty first second firstFactor scalarParameter
  first_regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 first D
  second_regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 second D
  zero : ∀ q∈D \ interior D, first q=0 ∧ second q=0

/-- Both defining charts, their disjointness, compactness, and a core inside the truncation
are hypotheses on the fixed geometry. All points of this carrier are ambient manifold
interior points, as on a double. No local or global derivative bound is assumed. -/
theorem two_end_C1_derivative_bound (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (hdis : Disjoint c.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hcSrc : c.chart.source ⊆ (𝓡∂ 3).interior M) (hbSrc : b.chart.source ⊆ (𝓡∂ 3).interior M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D →
    (D ⊆ (𝓡∂ 3).interior M) →
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F Z : M → ℝ) (a s : ℝ),
      C1InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter) scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ x∈D \ interior D, F x=0 ∧ Z x=0) →
      ∀ q∈D, data.tangentNorm q (data.gradientWithin D Z q) ≤ C := by
  intro D hD hcore hint
  let J := ClosedTraceFamily D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty
  let Q := fun (j : J) q => data.tangentNorm q (data.gradientWithin D j.second q)
  have boundary (p : M) (hpD : p ∈ D) (hout : p∉interior D) :
      C1TensorOuterGradientNeighborhood D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty p := by
    rcases two_end_cut_faces c b R T hR hT hdis hcore p hpD with hi | ⟨hleft,hr⟩ | ⟨hright,ht⟩
    · exact (hout hi).elim
    · have est := two_end_outer_sphere_c1_tensor_gradient_neighborhood data c b hdis R T hR hT
        (c.chart p) hr (c.chart.map_source hleft) hcSrc hcore scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp
      rw [c.chart.left_inv hleft] at est
      exact est
    · have hcore' : (b.chart.source ∪ c.chart.source)ᶜ ⊆ interior (twoEndTruncation b c T R) := by
        rw [union_comm b.chart.source c.chart.source,twoEndTruncation_comm b c T R]
        exact hcore
      have est := two_end_outer_sphere_c1_tensor_gradient_neighborhood data b c hdis.symm T R hT hR
        (b.chart p) ht (b.chart.map_source hright) hbSrc hcore' scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp
      rw [b.chart.left_inv hright,twoEndTruncation_comm b c T R] at est
      exact est
  have localBound (p : M) (hpD : p∈D) : ∃ N∈𝓝[D] p, ∃ C≥(0:ℝ), ∀ j : J, ∀ q∈N, Q j q≤C := by
    by_cases hi : p∈interior D
    · obtain ⟨N,hn,C,hC,heval⟩ := manifold_C1_tensor_gradient_neighborhood D data scale floor ceiling cap δ τ ε size
        hs ρ P₀ P₁ penalty hρ h₀ h₁ hp p ⟨hi,hint hpD⟩
      refine ⟨N ∩ interior D,mem_nhdsWithin_of_mem_nhds (inter_mem hn (isOpen_interior.mem_nhds hi)),C,hC,?_⟩
      intro j q hq
      change data.tangentNorm q (data.gradientWithin D j.second q) ≤ C
      rw [data.gradientWithin_eq_gradient_of_mem_interior D j.second hq.2]
      exact heval j.tensorParameter j.first j.second j.firstFactor j.scalarParameter j.interior_pair q hq.1
    · obtain ⟨N,hn,C,hC,heval⟩ := boundary p hpD hi
      exact ⟨N,hn,C,hC,fun j => heval j.tensorParameter j.first j.second j.firstFactor j.scalarParameter j.interior_pair j.first_regular j.second_regular j.zero⟩
  obtain ⟨C,hC,all⟩ := compact_family_bound hD Q localBound
  refine ⟨C,hC,?_⟩
  intro t F Z a s hpair hF hZ hz q hq
  exact all ⟨t,F,Z,a,s,hpair,hF,hZ,hz⟩ q hq

/-- Specialization to classical fields. -/
theorem two_end_second_derivative_bound (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (hdis : Disjoint c.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hcSrc : c.chart.source ⊆ (𝓡∂ 3).interior M) (hbSrc : b.chart.source ⊆ (𝓡∂ 3).interior M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D →
    (D ⊆ (𝓡∂ 3).interior M) →
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F Z : M → ℝ) (a s : ℝ),
      InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter) scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 Z D →
      (∀ x∈D \ interior D, F x=0 ∧ Z x=0) →
      ∀ q∈D, data.tangentNorm q (data.gradientWithin D Z q) ≤ C := by
  intro D hD hcore hint
  obtain ⟨C,hC,he⟩ := two_end_C1_derivative_bound data c b hdis R T hR hT hcSrc hbSrc
    scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp hD hcore hint
  refine ⟨C,hC,?_⟩
  intro t F Z a s hpair hF hZ hz
  refine he t F Z a s ?_ hF (hZ.of_le (by norm_num)) hz
  exact ⟨hpair.first_regular, fun q hq => (hpair.second_regular q hq).of_le (by norm_num),
    hpair.first_factor, hpair.parameter, hpair.first_equation, hpair.second_equation,
    hpair.height, hpair.value, hpair.capillarity⟩

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.two_end_cut_faces
#print axioms JSPPenrose.FixedAxisFreezing.two_end_second_derivative_bound
#print axioms JSPPenrose.FixedAxisFreezing.two_end_C1_derivative_bound
