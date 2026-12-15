module
public import GeneralChartGain
import all RealChartResidualCorrection
public import JSPPenrose.LocalAxialRotation

/-! An arbitrarily oriented frozen trace with small L² error gives uniform affine improvement. -/
@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology ContDiff ENNReal RealInnerProductSpace
theorem exists_affine_gain_of_small_frozen_residual {r ℓ D S : ℝ} (hr : 0<r) (hℓ : 0<ℓ)
    (hℓ1 : ℓ≤1) (hS : 0≤S) :
    ∃ β > (0:ℝ), β<1 ∧ ∃ ρ > (0:ℝ), ρ<1/16 ∧ ρ<r ∧ ∃ ξ > (0:ℝ),
    ∀ (d : SpatialPoint) (w χ s : SpatialPoint → ℝ) (U : Set SpatialPoint),
      ‖d‖=1 → IsOpen U → closedBall 0 r ⊆ U → ContDiffOn ℝ 2 w U →
      let I := closedBall (0:SpatialPoint) r
      let res := fun y => principalValue (fun z => axialPrincipalMatrix (χ z) d) w y-s y
      (∀ x ∈ I, |w x|≤1) → (∫ x in I, ‖gradient w x‖^2)≤D →
      ContinuousOn χ I → (∀ x ∈ I, ℓ≤χ x ∧ χ x≤1) →
      ContinuousOn s I → (∀ x ∈ I, |s x|≤S) →
      MemLp res 2 (volume.restrict I) → (∫ x in I, res x^2)≤ξ →
      ∃ (m : SpatialPoint →L[ℝ] ℝ) (b : ℝ), ‖m‖≤4/ρ ∧ |b|≤2 ∧
        ∀ x ∈ closedBall (0:SpatialPoint) ρ, |w x-(m x+b)| ≤ ρ^(1+β) := by
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρr,ε,hε,hε1,hgain⟩ := exists_coordinate_axis_affine_gain (D:=D) hr hℓ hS
  obtain ⟨ξ,hξ,hsmall⟩ := small_real_axial_solution hℓ hℓ1 hε
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρr,ξ,hξ,?_⟩
  intro d w χ s U hd ho hIU hw I res hval hgrad hχ hχr hsc hs hmem hres
  let E := axisAligningIsometry d
  have hpre : E ⁻¹' I = I := by simpa only [I,map_zero] using E.preimage_closedBall 0 r
  have hMaps (x : SpatialPoint) (hx : x ∈ I) : E x ∈ I := by change x ∈ E ⁻¹' I; rwa [hpre]
  have hmeas := E.measurePreserving.restrict_preimage_emb E.toHomeomorph.measurableEmbedding I
  rw [hpre] at hmeas
  let wr := w ∘ E
  let χr := χ ∘ E
  let sr := s ∘ E
  let resr := fun x => principalValue (fun z => axialPrincipalMatrix (χr z) (spatialDirection 0)) wr x-sr x
  let V := E ⁻¹' U
  have hrot : ContDiffOn ℝ 2 wr V := hw.comp E.contDiff.contDiffOn (fun _ h => h)
  have hresrot : resr =ᵐ[volume.restrict I] res ∘ E := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    exact congrArg (fun t => t-s (E x)) (LocalAxis.axial_principal_value_aligned_pullback χ d hd w x
      (hw.contDiffAt (ho.mem_nhds (hIU (hMaps x hx)))))
  have hmemr : MemLp resr 2 (volume.restrict I) :=
    (memLp_congr_ae hresrot).mpr (hmem.comp_measurePreserving hmeas)
  have herr : (∫ x in I, resr x^2)≤ξ := by
    calc
      _ = ∫ x in I, (res (E x))^2 := integral_congr_ae (hresrot.mono fun x h => congrArg (fun t:ℝ => t^2) h)
      _ = ∫ x in I, res x^2 := hmeas.integral_comp E.toHomeomorph.measurableEmbedding (fun x => res x^2)
      _ ≤ ξ := hres
  have hχrC : ContinuousOn χr I := hχ.comp E.continuous.continuousOn hMaps
  have hsrC : ContinuousOn sr I := hsc.comp E.continuous.continuousOn hMaps
  have hc := hsmall I isClosed_closedBall.measurableSet (spatialDirection 0) (by simp [spatialDirection])
    χr resr (hχrC.aestronglyMeasurable isClosed_closedBall.measurableSet) (fun x hx => hχr _ (hMaps x hx)) hmemr herr
  have hnorm (x : SpatialPoint) : ‖gradient wr x‖ = ‖gradient w (E x)‖ := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (w ∘ E.toContinuousLinearEquiv) x‖ = _
    rw [E.toContinuousLinearEquiv.comp_right_fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
  have henergy : (∫ x in I, ‖gradient wr x‖^2)≤D := by
    simp_rw [hnorm]
    exact (hmeas.integral_comp E.toHomeomorph.measurableEmbedding (fun x => ‖gradient w x‖^2)).le.trans hgrad
  obtain ⟨m,k,hm,hk,hrw⟩ := hgain 0 V wr χr sr (ho.preimage E.continuous) (fun x hx => hIU (hMaps x hx))
    hrot (fun x hx => hval _ (hMaps x hx)) henergy ((hχrC.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
    (fun x hx => hχr _ (hMaps x (ball_subset_closedBall hx)))
    ((hsrC.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
    (fun x hx => hs _ (hMaps x (ball_subset_closedBall hx))) hc
  obtain ⟨n,hn,hnerr⟩ := transport_normalized_gain_through_isometry E w m k hm hrw
  exact ⟨n,k,hn,hk,hnerr⟩
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.exists_affine_gain_of_small_frozen_residual
