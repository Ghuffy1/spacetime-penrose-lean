module
public import OuterFaceSmooth
public import JSPPenrose.LocalizedNaturalGrowthHolder
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterFace
open Metric Set Filter MeasureTheory NeumannReflection FixedProfileJet
open scoped ContDiff Topology ENNReal RealInnerProductSpace

local notation "e" => spatialDirection
private theorem plane_partial_zero {U : Set SpatialPoint} (hU : IsOpen U)
    (f : SpatialPoint → ℝ) (A : SpatialPoint →L[ℝ] ℝ) (x : SpatialPoint) (hx : x ∈ U)
    (hplane : x 0 = 0) (hzero : ∀ y ∈ U, y 0 = 0 → f y = 0)
    (hA : HasFDerivWithinAt f A (U ∩ closedUpperHalfSpace (0 : SpatialIndex)) x) (i : SpatialIndex) (hi : i ≠ 0) : A (e i) = 0 := by
  let line := fun t : ℝ => x + t • e i
  have hline : HasDerivAt line (e i) 0 := by
    simpa only [line,one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
  have h0 : line 0 = x := by simp [line]
  have hball : ∀ᶠ t in 𝓝 0, line t ∈ U := hline.continuousAt (h0.symm ▸ hU.mem_nhds hx)
  have hface (t : ℝ) : line t 0 = 0 := by simp [line,spatialDirection,hplane,Ne.symm hi]
  have hu : ∀ᶠ t in 𝓝 0, line t ∈ U ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    hball.mono fun t ht => ⟨ht,le_of_eq (hface t).symm⟩
  have hcomp := hA.comp_hasDerivAt_of_eq 0 hline hu h0.symm
  have hz : f ∘ line =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    hball.mono fun t ht => hzero (line t) ht (hface t)
  simpa only [deriv_const] using hcomp.deriv.symm.trans hz.deriv_eq

theorem odd_gradient_on_ball_of_c1 (r : ℝ) (z : SpatialPoint → ℝ)
    (hz : ContDiffOn ℝ 1 z (ball 0 r))
    (hzero : ∀ x∈ball (0:SpatialPoint) r, x 0=0 → z x=0) :
    ContDiffOn ℝ 1 (signedExtension 0 (-1) z) (ball 0 r) ∧
    ∀ x∈ball (0:SpatialPoint) r, gradient (signedExtension 0 (-1) z) x =
      oddVector 0 (gradient z) x := by
  let U := ball (0:SpatialPoint) r
  let H := U ∩ closedUpperHalfSpace (0:SpatialIndex)
  have hu : UniqueDiffOn ℝ H := by
    simpa only [H,inter_comm] using (uniqueDiffOn_closedUpperHalfSpace (0:SpatialIndex)).inter (isOpen_ball (x:=0) (ε:=r))
  have hc : ContDiffOn ℝ 1 z H := hz.mono inter_subset_left
  have hi (x : SpatialPoint) (hx : x∈U) : reflection 0 x∈U := by
    simpa only [U,mem_ball,dist_zero_right,(reflection (0:SpatialIndex)).norm_map] using hx
  obtain ⟨hreg, hrow⟩ := signed_extension_C1_of_plane_jet
    (U:=U) isOpen_ball hi (-1) z hc
    (fun x hx hp => by rw [hzero x hx hp]; ring)
    (fun x hx hp i => by
      by_cases h : i=0
      · subst i
        simp [reflectionSign]
      · have hd := plane_partial_zero isOpen_ball z _ x hx hp hzero
            ((hc.differentiableOn one_ne_zero) x ⟨hx,le_of_eq hp.symm⟩).hasFDerivWithinAt i h
        dsimp only [H] at hd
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


end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.odd_gradient_on_ball_of_c1
