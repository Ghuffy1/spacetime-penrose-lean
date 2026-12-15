import JSPPenrose.PreparedHolderFamilyGrowth
import JSPPenrose.ClassicalCapillaryIntrinsicEquation
import JSPPenrose.CapillaryPrescribedTraceContinuity
import JSPPenrose.CapillaryCoreStability

/-! The actual Dirichlet solution of the first capillary equation varies
continuously in the uniform norm on families of prescriptions on the closed cut
with a common physical C¹ bound on the two-ended cut. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JSPPenrose.ChartComparison
open Filter Set Manifold FixedProfileJet OuterAtlas ManifoldMixedGraph
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem prepared_holder_prescription_continuity (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T)
    (n τ : ℝ) (hn : 4 ≤ n) (hτ : 0 < τ) :
    let D := twoEndTruncation c b R T
    let P := {Z : M → ℝ // ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D ∧ CutChartGradientHolder D Z}
    ∃ Φ : P → M → ℝ,
      (∀ Z, Continuous (Φ Z) ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (Φ Z) D ∧
        (∀ x ∉ interior D, Φ Z x = 0) ∧ ClassicalCapillaryFirstOn data D Z.val (Φ Z) n 0 τ ∧
        ∀ H, Continuous H → (∀ x ∉ interior D, H x = 0) →
          ClassicalCapillaryFirstOn data D Z.val H n 0 τ → H = Φ Z) ∧
      ∀ (V G : ℝ), 0 ≤ G → ∀ Z : P, (∀ x ∈ D, |Z.val x| ≤ V) →
        (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D Z.val x) ≤ G) →
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Z' : P, (∀ x ∈ D, |Z'.val x| ≤ V) →
          (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D Z'.val x) ≤ G) →
          (∀ x ∈ D, |Z'.val x - Z.val x| < δ) → ∀ x, |Φ Z' x - Φ Z x| < ε := by
  classical
  intro D P
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  obtain ⟨_,_,_,solve⟩ := prepared_closed_holder_classical_first seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  have select (Z : P) : ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D ∧
      (∀ x ∉ interior D, F x = 0) ∧ ClassicalCapillaryFirstOn data D Z.val F n 0 τ := by
    obtain ⟨F,cont,off,reg,eq,_,_⟩ := solve Z.val Z.property.1 n τ hn hτ Z.property.2
    exact ⟨F,cont,reg,off,eq⟩
  choose Φ result using select
  obtain ⟨d,hd,_,edge,estimate⟩ := prepared_holder_first_family_growth seed data c b r₁ r₂ rate
    geometry R T hR hT largeR largeT
  have npos : 0 < n := by linarith only [hn]
  have reg (Z : P) (x : M) (hx : x ∈ interior D) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (Φ Z) x :=
    ((result Z).2.1 x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have pde (Z : P) (x : M) (hx : x ∈ interior D) :
      CapillaryTrace.traceValue data Z.val (Φ Z) n npos x = τ * Φ Z x := by
    simpa only [zero_mul,add_zero] using classical_capillary_intrinsic_equation data npos
      (result Z).2.2.2 hx (geometry.interior x) (reg Z x hx)
  refine ⟨Φ,?_,?_⟩
  · intro Z
    obtain ⟨cont,hreg,off,eq⟩ := result Z
    refine ⟨cont,hreg,off,eq,?_⟩
    intro H hH offH eqH
    obtain ⟨G,_,_,_,_,only,_⟩ := solve Z.val Z.property.1 n τ hn hτ Z.property.2
    exact (only H hH offH eqH).trans (only (Φ Z) cont off eq).symm
  intro V G hG Z vals grads ε hε
  obtain ⟨A,hA,growth⟩ := estimate n τ V G hn hτ hG
  have bound (W : P) (hv : ∀ x ∈ D, |W.val x| ≤ V)
      (hg : ∀ x ∈ D, data.tangentNorm x (data.gradientWithin D W.val x) ≤ G) :=
    growth W.val (Φ W) W.property.1 W.property.2 hv hg (result W).1 (result W).2.2.1 (result W).2.2.2
  let r := ε / (4*A)
  have hr : 0 < r := div_pos hε (by positivity)
  have radius : A*r + A*r = ε/2 := by
    dsimp only [r]
    field_simp [hA.ne']
    <;> ring
  let K := D ∩ {x | r ≤ d x}
  have compactK : IsCompact K := compact.inter_right (isClosed_le continuous_const hd.continuous)
  have inCut {x : M} (hx : x ∈ K) : x ∈ interior D := by
    by_contra outside
    have zero := (edge x).mp ⟨subset_closure hx.1,outside⟩
    have large : r ≤ d x := hx.2
    linarith only [hr,zero,large]
  obtain ⟨δ,hδ,modulus⟩ := CapillaryTrace.compact_trace_prescribed_value_modulus data K compactK
    (Φ Z) Z.val n npos (fun x hx => reg Z x (inCut hx))
    (fun x hx => Z.property.1.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp (inCut hx))) (τ*(ε/2)) (mul_pos hτ (half_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro Z' vals' grads' close
  have near (x : M) (hx : x ∈ D) (small : d x ≤ r) : |Φ Z x - Φ Z' x| ≤ ε/2 := by
    calc
      |Φ Z x - Φ Z' x| ≤ |Φ Z x| + |Φ Z' x| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Φ Z x) (-(Φ Z' x))
      _ ≤ A*d x + A*d x := add_le_add (bound Z vals grads x hx) (bound Z' vals' grads' x hx)
      _ ≤ A*r + A*r := add_le_add (mul_le_mul_of_nonneg_left small hA.le)
          (mul_le_mul_of_nonneg_left small hA.le)
      _ = ε/2 := radius
  have boundary (x : M) (hx : x ∈ K) (side : x ∉ interior K ∨ (𝓡∂ 3).IsBoundaryPoint x) :
      |Φ Z x - Φ Z' x| ≤ ε/2 := by
    apply near x hx.1
    by_contra! high
    have openSet : IsOpen (interior D ∩ {p | r < d p}) :=
      isOpen_interior.inter (isOpen_lt continuous_const hd.continuous)
    have sub : interior D ∩ {p | r < d p} ⊆ K :=
      fun y hy => ⟨interior_subset hy.1,(show r < d y from hy.2).le⟩
    have inner := interior_maximal sub openSet (show x ∈ interior D ∩ {p | r < d p} from ⟨inCut hx,high⟩)
    rcases side with topological | physical
    · exact topological inner
    · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp (geometry.interior x) physical
  have core := CapillaryTrace.profile_residual_stability_on_compact_domain data K compactK
    (Φ Z) (Φ Z') Z'.val n npos 0 τ le_rfl hτ (ε/2) (half_pos hε).le
    (result Z).1.continuousOn (result Z').1.continuousOn
    (fun x hx => reg Z x (inCut (interior_subset hx.1)))
    (fun x hx => reg Z' x (inCut (interior_subset hx.1))) boundary
    (fun x hx => by
      have hk : x ∈ K := interior_subset hx.1
      rw [zero_mul,add_zero,← pde Z x (inCut hk)]
      exact (modulus x hk Z'.val (close x hk.1)).le)
    (fun x hx => by simpa only [zero_mul,add_zero] using pde Z' x (inCut (interior_subset hx.1)))
  intro x
  by_cases hx : x ∈ D
  · rw [abs_sub_comm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    by_cases hk : x ∈ K
    · exact core x hk
    · exact near x hx (le_of_lt (not_le.mp (fun high => hk ⟨hx,high⟩)))
  · have off : x ∉ interior D := fun hi => hx (interior_subset hi)
    simpa only [(result Z').2.2.1 x off,(result Z).2.2.1 x off,sub_self,abs_zero] using hε

end JSPPenrose.ChartComparison
