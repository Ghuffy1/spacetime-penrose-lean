import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleMean
import JSPPenrose.AMExampleOutward

/-! A disjoint enclosing surface has a point strictly beyond the horizon with positive outward expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}


set_option synthInstance.maxHeartbeats 140000

include B in
theorem horizon : ((I₃).boundary X).Nonempty := by
  obtain ⟨v,hv⟩ := exists_norm_eq V (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨p,hp,hx⟩ := B.bij.surjOn (show v ∈ {z : V | 1 ≤ ‖z‖} from hv.ge)
  exact ⟨p,(B.onBoundary p).mpr ⟨hp,by rw [hx,hv]⟩⟩

variable {Z : ClosedSurface X} (R : CompactEnclosure Z ((I₃).boundary X))

theorem maximum (hd : Disjoint ((I₃).boundary X) Z.carrier) :
    ∃ z : Z.carrier, z.val ∈ B.C ∧ 1 < ‖B.x z.val‖ ∧
      ∀ v ∈ R.region, B.f v ≤ B.f z.val := by
  obtain ⟨a,ha⟩ := B.horizon
  have ha' : a ∈ interior R.region := by
    by_contra nh
    exact Set.disjoint_left.mp hd ha (R.frontier_subset
      ((mem_frontier_iff_notMem_interior (R.boundary_subset ha)).mpr nh))
  obtain ⟨u,hu,hs⟩ := _root_.mem_closure_iff.mp (B.toClosure ((B.onBoundary a).mp ha).1)
    (interior R.region) isOpen_interior ha'
  obtain ⟨z,hz,hm⟩ := R.isCompact.exists_isMaxOn ⟨u,interior_subset hu⟩
    B.fReg.continuous.continuousOn
  have hr : 1 < ‖B.x z‖ := by
    have h₁ := ((B.inside u).mp hs).2
    have h₂ : B.f u ≤ B.f z := hm (interior_subset hu)
    unfold f quadraticRadius at h₂
    nlinarith [norm_nonneg (B.x z)]
  have hc : z ∈ B.C := by
    by_contra h
    obtain ⟨v,hv,he⟩ := B.other
    exact hr.ne (by rw [he z h,hv])
  have hi : (I₃).IsInteriorPoint z := by
    rw [(I₃).isInteriorPoint_iff_not_isBoundaryPoint z]
    exact fun h => hr.ne' ((B.onBoundary z).mp h).2
  have hf : z ∈ frontier R.region := by
    apply (mem_frontier_iff_notMem_interior hz).mpr
    intro hz'
    have hl : IsLocalMax B.f z := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hz')
    let v := B.flat.gradient B.f z
    have hl' : IsLocalMax B.f (chartRay z v 0) := by simpa only [chartRay_zero] using hl
    have hline := hl'.comp_continuous (chartRay_continuousAt_zero z v hi)
    have hzero := hline.hasDerivAt_eq_zero
      (chartRay_comp_hasDerivAt z v hi (B.fReg.mdifferentiable (by simp) z))
    exact (pow_pos (B.pos z) 2).ne' ((B.normGrad hc).symm.trans hzero)
  exact ⟨⟨z,R.frontier_subset hf⟩,hc,hr,fun _ h => hm h⟩

theorem noTrap (hreg : closure (interior R.region) = R.region)
    (hfr : frontier R.region = Z.carrier)
    (hi : ∀ p : Z.carrier, (I₃).IsInteriorPoint (p : X))
    (hd : Disjoint ((I₃).boundary X) Z.carrier) :
    ¬ Z.IsComponentwiseWeaklyTrapped B.d (R.outwardNormal B.d hreg hfr hi) := by
  intro ht
  obtain ⟨z,hc,hr,hm⟩ := B.maximum R hd
  let N := R.outwardNormal B.d hreg hfr hi
  have hl : IsLocalMax (B.f ∘ Z.embedded.map) z :=
    Eventually.of_forall (fun t => hm _ (R.surface_subset t.property))
  have hn := outward_nonneg B.d R hreg hfr hi z B.fReg hm
  have hpos := B.strictAtMax N hc hr hl hn
  obtain ⟨s,he⟩ := (Z.isComponentwiseWeaklyTrapped_iff_exists_signs B.d N).mp ht
  have h := he z
  rw [B.expansion] at h
  exact hpos.not_ge h

theorem outermost : B.d.HasOutermostBoundary := by
  rintro ⟨S,hd,R,hreg,hfr,_,ht⟩
  exact B.noTrap R hreg hfr (S.isInterior_of_disjoint_boundary hd) hd ht

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
