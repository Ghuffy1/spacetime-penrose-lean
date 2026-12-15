module
public import OuterFaceFlux
public import JSPPenrose.LocalizedNaturalGrowthHolder
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterFace
open Metric Set Filter MeasureTheory NeumannReflection FixedProfileJet
open scoped ContDiff Topology ENNReal RealInnerProductSpace

theorem odd_gradient_on_ball (r : ℝ) (z : SpatialPoint → ℝ)
    (hz : ContDiffOn ℝ 2 z (ball 0 r))
    (hzero : ∀ x∈ball (0:SpatialPoint) r, x 0=0 → z x=0) :
    ContDiffOn ℝ 1 (signedExtension 0 (-1) z) (ball 0 r) ∧
    ∀ x∈ball (0:SpatialPoint) r, gradient (signedExtension 0 (-1) z) x =
      oddVector 0 (gradient z) x := by
  let U := ball (0:SpatialPoint) r
  let H := U ∩ closedUpperHalfSpace (0:SpatialIndex)
  have hu : UniqueDiffOn ℝ H := by
    simpa only [H,inter_comm] using (uniqueDiffOn_closedUpperHalfSpace (0:SpatialIndex)).inter (isOpen_ball (x:=0) (ε:=r))
  have hc : ContDiffOn ℝ 2 z H := hz.mono inter_subset_left
  have hi (x : SpatialPoint) (hx : x∈U) : reflection 0 x∈U := by
    simpa only [U,mem_ball,dist_zero_right,(reflection (0:SpatialIndex)).norm_map] using hx
  obtain ⟨hreg, hrow⟩ := signed_extension_C1_of_plane_jet
    (U:=U) isOpen_ball hi (-1) z (hc.of_le (by norm_num))
    (fun x hx hp => by rw [hzero x hx hp]; ring)
    (fun x hx hp i => by
      by_cases h : i=0
      · subst i
        simp [reflectionSign]
      · have hd := (dirichlet_tangent_jet_zero (U:=U) isOpen_ball z hc hzero x hx hp).1 i h
        simp only [hd,mul_zero])
  refine ⟨hreg,?_⟩
  have hd (y : SpatialPoint) (hy : y∈U) (hp : 0≤y 0) :
      fderivWithin ℝ z (U ∩ closedUpperHalfSpace (0:SpatialIndex)) y = fderiv ℝ z y :=
    ((hz.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)).fderivWithin (hu y ⟨hy,hp⟩)
  intro x hx
  ext i
  rw [oddVector_apply]
  have eq := hrow x hx i
  rw [gradient_coordinate_apply]
  change fderiv ℝ (signedExtension 0 (-1) z) x (spatialDirection i) = _
  rw [eq]
  by_cases h : 0≤x 0
  · simp only [signedExtension_of_nonneg 0 _ _ h, hd x hx h, gradient_coordinate_apply]
    rfl
  · have hneg := lt_of_not_ge h
    have hrefl : 0≤reflection 0 x 0 := by rw [reflection_apply_normal]; linarith
    simp only [signedExtension_of_neg 0 _ _ hneg, hd _ (hi x hx) hrefl,
      gradient_coordinate_apply, neg_one_mul]
    rfl

theorem oddVector_memLp (r : ℝ) (v : SpatialPoint → SpatialPoint)
    (hv : MemLp v 2 (volume.restrict (ball 0 r ∩ upperHalfSpace 0))) :
    MemLp (oddVector 0 v) 2 (volume.restrict (ball 0 r)) := by
  apply MemLp.of_eval_piLp
  intro i
  simpa only [oddVector_apply] using
    memLp_signedExtension_on_ball 0 (-reflectionSign 0 i) r (0:SpatialPoint) (by simp) (hv.eval_piLp i)

theorem signed_measurable (a : ℝ) {v : SpatialPoint → ℝ} (hv : Measurable v) :
    Measurable (signedExtension 0 a v) :=
  Measurable.ite (measurableSet_le measurable_const (EuclideanSpace.proj 0).continuous.measurable)
    hv (measurable_const.mul (hv.comp (reflection 0).continuous.measurable))

/-- Reflection and zero extension convert a Hessian mass estimate on the positive side into the full-ball estimate in the oscillation theorem. -/
theorem odd_face_source_mass (r ρ E β : ℝ) (hE : 0≤E) (H : SpatialPoint → ℝ)
    (hH : Measurable ((ball (0:SpatialPoint) r ∩ upperHalfSpace 0).indicator H))
    (hmass : ∀ x∈ball (0:SpatialPoint) r ∩ upperHalfSpace 0, ∀ t, 0<t → t≤2*ρ →
      (∫⁻ y in closedBall x t ∩ upperHalfSpace 0, ENNReal.ofReal (H y)) ≤ ENNReal.ofReal (E*t^(1+β))) :
    let O := ball (0:SpatialPoint) r ∩ upperHalfSpace 0
    ∀ x t, 0<t → t≤ρ →
      (∫⁻ y in ball x t, ENNReal.ofReal (evenExtension 0 (O.indicator H) y)) ≤
      ENNReal.ofReal ((2*(E*2^(1+β)))*t^(1+β)) := by
  let O := ball (0:SpatialPoint) r ∩ upperHalfSpace 0
  have hh := measurableSet_upperHalfSpace (dimension:=3) (0:SpatialIndex)
  have hO : MeasurableSet O := measurableSet_ball.inter hh
  have ha : ∀ y∈O, ∀ t, 0<t → t≤2*ρ →
      (∫⁻ z in closedBall y t, ENNReal.ofReal ((upperHalfSpace 0).indicator H z))≤ENNReal.ofReal (E*t^(1+β)) := by
    intro y hy t ht htr
    have heq : (fun z => ENNReal.ofReal ((upperHalfSpace 0).indicator H z)) =
        (upperHalfSpace 0).indicator (fun z => ENNReal.ofReal (H z)) := by
      funext z
      by_cases h : z∈upperHalfSpace (dimension:=3) 0 <;> simp [h]
    rw [heq,setLIntegral_indicator hh,inter_comm]
    exact hmass y hy t ht htr
  have hglobal := morrey_of_zero_extension O hO ((upperHalfSpace 0).indicator H) ρ E β hE ha
  have hf : O.indicator ((upperHalfSpace 0).indicator H) = O.indicator H := by
    funext x
    by_cases hx : x∈O
    · simp [hx,hx.2]
    · simp [hx]
  rw [hf] at hglobal
  exact evenExtension_morrey_bound 0 (O.indicator H) hH ρ (E*2^(1+β)) (1+β)
    (mul_nonneg hE (Real.rpow_nonneg (by norm_num) _)) hglobal

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.odd_gradient_on_ball
#print axioms JSPPenrose.OuterFace.odd_face_source_mass

