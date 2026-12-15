import TwoEndVariationalBalance
import Mathlib.Topology.Semicontinuity.Basic

/-! The high-value truncation test is supported strictly inside both Dirichlet spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Set Manifold ManifoldMixedGraph
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance highMeas : MeasurableSpace M := borel M
local instance highBorel : BorelSpace M := ⟨rfl⟩

def cutValueTest (D : Set M) (Z : M → ℝ) (B : ℝ) : M → ℝ :=
  D.indicator (fun q => Real.smoothTransition (Z q-B))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A positive threshold and zero outer trace put the support strictly inside
the cut. The zero extension inherits the interior regularity of the field. -/
theorem global_value_cutoff {D : Set M} (hD : IsCompact D) (Z : M → ℝ) (B : ℝ) (hB : 0<B)
    (hZ : ContinuousOn Z D) (hz : ∀ q∈D \ interior D, Z q=0)
    {k : ℕ∞} (hreg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) k Z (interior D)) :
    HasCompactSupport (cutValueTest D Z B) ∧ tsupport (cutValueTest D Z B) ⊆ interior D ∧
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) k (cutValueTest D Z B) := by
  classical
  let K := D ∩ Z ⁻¹' Ici B
  have hc : IsCompact K := hZ.upperSemicontinuousOn.isCompact_inter_preimage_Ici hD B
  have sub : tsupport (cutValueTest D Z B) ⊆ K := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases hin : x∈D
    · refine ⟨hin,?_⟩
      change B≤Z x
      by_contra! h
      exact hx (by simp [cutValueTest,hin,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)])
    · exact (hx (by simp [cutValueTest,hin])).elim
  have inside : K⊆interior D := by
    intro x hx
    by_contra out
    have h := hx.2
    change B≤Z x at h
    rw [hz x ⟨hx.1,out⟩] at h
    exact (not_le_of_gt hB) h
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans inside,?_⟩
  intro x
  by_cases hi : x∈interior D
  · have hs : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) k (fun q => Real.smoothTransition (Z q-B)) x :=
      (Real.smoothTransition.contDiff (n:=k)).contMDiff.contMDiffAt.comp x
        (((hreg x hi).contMDiffAt (isOpen_interior.mem_nhds hi)).sub contMDiffAt_const)
    apply hs.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy using indicator_of_mem (interior_subset hy) _
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hi (inside (sub h))))

/-- The actual global variational equation can be tested with the smooth
high-value cutoff on a closed Dirichlet truncation. The physical bulk and
drift integrals use the unextended test there, including its gradient. -/
theorem global_variational_high_cutoff {D : Set M} (hD : IsCompact D) (data : SmoothInitialData M)
    (p : OriginalProfileInput M) (B : ℝ) (hB : 0<B) (hint : D⊆(𝓡∂ 3).interior M)
    (hZ : ContinuousOn p.prescribed D) (hz : ∀ q∈D \ interior D, p.prescribed q=0)
    (hs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ p.prescribed (interior D))
    (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates data p (interior D))
    (u : IntrinsicH1 data (interior D) hc) (eqn : original_variational_balance_on_cut data p (interior D) hc e u) :
    let β := fun q => Real.smoothTransition (p.prescribed q-B)
    let S := IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
      p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
    let J := IntrinsicFixedProfileSecondMap.vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
    ∃ t : EnergyGenerator data (interior D) hc,
      (EnergyGenerator.toSmooth data hc t : M → ℝ)=cutValueTest D p.prescribed B ∧
      e.coefficient.form hc u t = -(∫ q in interior D, S q*β q ∂data.volume) -
        (∫ q in interior D, data.metric.inner q (J q) (data.gradient β q) ∂data.volume) := by
  intro β S J
  have ⟨_,support,smooth⟩ := global_value_cutoff hD p.prescribed B hB hZ hz hs
  let t : EnergyGenerator data (interior D) hc := ⟨cutValueTest D p.prescribed B,smooth,support⟩
  refine ⟨t,rfl,?_⟩
  let φ := cutValueTest D p.prescribed B
  let N := IntrinsicFixedProfileSecondMap.boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
    p.homotopy p.boundaryWeight p.switch
  have h := eqn t
  change e.coefficient.form hc u t = -(∫ q in interior D, S q*φ q ∂data.volume) -
    (∫ q in interior D, data.metric.inner q (J q) (data.gradient φ q) ∂data.volume) -
    (∫ q in (𝓡∂ 3).boundary M, φ q*N q ∂data.surfaceAreaMeasure) at h
  have zeroSurf : (∫ q in (𝓡∂ 3).boundary M, φ q*N q ∂data.surfaceAreaMeasure)=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    have out : q∉tsupport φ := fun hmem =>
      ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).mp hq (hint (interior_subset (support hmem)))
    rw [image_eq_zero_of_notMem_tsupport out,zero_mul]
  have values (q : M) (hq : q∈interior D) : φ q=β q := indicator_of_mem (interior_subset hq) _
  have gradients (q : M) (hq : q∈interior D) : data.gradient φ q=data.gradient β q := by
    apply data.gradient_eq_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hq] with y hy using values y hy
  rw [zeroSurf,sub_zero] at h
  rw [h]
  congr 1
  · congr 1
    exact setIntegral_congr_fun isOpen_interior.measurableSet (fun y hy => congrArg (S y * ·) (values y hy))
  · exact setIntegral_congr_fun isOpen_interior.measurableSet (fun y hy =>
      congrArg (data.metric.inner y (J y)) (gradients y hy))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.global_value_cutoff
#print axioms JSPPenrose.FixedProfileJet.global_variational_high_cutoff
