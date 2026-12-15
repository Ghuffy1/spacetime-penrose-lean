import IntrinsicCutTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Localize an arbitrary compact C¹ test inside the physical cut using
a finite smooth partition. Its gradient is the sum of the localized gradients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Metric MeasureTheory Filter Manifold SmoothCoordinateChart ManifoldMixedGraph OuterAtlas
open scoped Topology ContDiff Manifold BigOperators
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance compactTestMeas : MeasurableSpace M := borel M
local instance compactTestBorel : BorelSpace M := ⟨rfl⟩

theorem physical_C1_compact_test [SigmaCompactSpace M] (data : SmoothInitialData M) (p : OriginalProfileInput M)
    {D : Set M} (sol : RegularVariationalCut data p D) (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q)
    (hρ : Continuous p.sourceWeight) (h₀ : Continuous p.penaltyZero) (h₁ : Continuous p.penaltyOne) (hp : Continuous p.penalty)
    (V : M → ℝ) (hV : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 V) (compactV : HasCompactSupport V)
    (inside : tsupport V⊆interior D) :
    Integrable (physicalTestWork data p V) data.volume ∧ (∫ q, physicalTestWork data p V q ∂data.volume)=0 := by
  classical
  let K := tsupport V
  have chartTest (q : K) : ∃ N : Set M, IsOpen N ∧ (q:M)∈N ∧ ∀ v : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 v → HasCompactSupport v → tsupport v⊆N →
      Integrable (physicalTestWork data p v) data.volume ∧ (∫ y, physicalTestWork data p v y ∂data.volume)=0 := by
    let c := interiorSmoothCoordinateChart (q:M)
    have src : (q:M)∈c.chart.source := mem_interiorSmoothCoordinateChart_source (hint q)
    let x := c.chart q
    let U := c.chart.target ∩ c.chart.symm ⁻¹' interior D
    have openU : IsOpen U := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target isOpen_interior
    have inU : x∈U := ⟨c.chart.map_source src,by simpa only [x,mem_preimage,c.chart.left_inv src] using inside q.2⟩
    obtain ⟨t,ht,sub⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds inU)
    let N := c.chart.source ∩ c.chart ⁻¹' ball x (t/2)
    have openN : IsOpen N := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball
    refine ⟨N,openN,⟨src,(show x∈ball x (t/2) from mem_ball_self (half_pos ht))⟩,?_⟩
    intro v vc vk vs
    exact physical_C1_test_on_chart_ball data p sol c (fun y _ => hint y) U openU inter_subset_left (fun _ hy => hy.2)
      x (t/2) ((closedBall_subset_ball (half_lt_self ht)).trans sub) hρ h₀ h₁ hp v vc vk vs
  choose N openN member localTest using chartTest
  obtain ⟨atlas,hcover⟩ := compactV.elim_finite_subcover N openN (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,member ⟨q,hq⟩⟩)
  let I := {i : K // i∈atlas}
  have finiteCover : K⊆⋃ i : I, N i.val := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := mem_iUnion₂.mp (hcover hq)
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,hqv⟩
  obtain ⟨ψ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) compactV.isClosed
    (fun i : I => N i.val) (fun i => openN i.val) finiteCover
  let piece := fun (i : I) (q : M) => ψ i q*V q
  have reg (i : I) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (piece i) := ((ψ i).contMDiff.of_le (by simp)).mul hV
  have each (i : I) := localTest i.val (piece i) (reg i)
    (compactV.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) (tsupport_mul_subset_left.trans (sub i))
  have total (q : M) : (∑ i : I, piece i q)=V q := by
    dsimp only [piece]
    rw [← Finset.sum_mul]
    by_cases h : q∈K
    · have eq : (∑ i : I, ψ i q)=1 := by simpa only [finsum_eq_sum_of_fintype] using ψ.sum_eq_one h
      rw [eq,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  have grad (q : M) : data.gradient V q=∑ i : I, data.gradient (piece i) q := by
    have eq : (fun y => ∑ i : I, piece i y)=V := funext total
    exact eq ▸ data.gradient_finite_sum_at piece q (fun i => (reg i).mdifferentiableAt one_ne_zero)
  have split : physicalTestWork data p V=fun q => ∑ i : I, physicalTestWork data p (piece i) q := by
    funext q
    unfold physicalTestWork physicalFluxPair
    rw [grad q,←total q]
    simp only [map_sum,Finset.mul_sum,Finset.sum_add_distrib]
  rw [split]
  refine ⟨integrable_finsetSum _ (fun i _ => (each i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (each i).1)]
  exact Finset.sum_eq_zero (fun i _ => (each i).2)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_C1_compact_test
