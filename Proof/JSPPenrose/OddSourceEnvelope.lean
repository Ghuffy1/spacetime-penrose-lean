module
public import JSPPenrose.KernelEnvelope
public import OddDirichletC1

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OuterFace
open Metric Set Filter MeasureTheory NeumannReflection FixedProfileJet
open scoped Topology ContDiff

def foldUpper (x : SpatialPoint) : SpatialPoint := WithLp.toLp 2 (fun i => if i=0 then |x i| else x i)

theorem foldUpper_continuous : Continuous foldUpper := by
  apply (PiLp.continuous_toLp 2 (fun _ : SpatialIndex => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases h : i=0 <;> simp only [h,ite_true,ite_false]
  · exact (PiLp.continuous_apply (p:=2) (β:=fun _ : SpatialIndex => ℝ) 0).abs
  · exact PiLp.continuous_apply (p:=2) (β:=fun _ : SpatialIndex => ℝ) i

theorem foldUpper_of_nonneg (x : SpatialPoint) (h : 0≤x 0) : foldUpper x=x := by
  ext i
  by_cases hi : i=0
  · subst i; simp [foldUpper,abs_of_nonneg h]
  · simp [foldUpper,hi]

theorem foldUpper_of_neg (x : SpatialPoint) (h : x 0<0) : foldUpper x=reflection 0 x := by
  ext i
  by_cases hi : i=0
  · subst i; simp [foldUpper,abs_of_neg h,reflectionSign]
  · simp [foldUpper,reflectionSign,hi]

theorem foldUpper_maps_closed_ball (R : ℝ) : MapsTo foldUpper (closedBall 0 R)
    (closedBall 0 R ∩ closedUpperHalfSpace (0:SpatialIndex)) := by
  intro x hx
  by_cases h : 0≤x 0
  · rw [foldUpper_of_nonneg x h]; exact ⟨hx,h⟩
  · rw [foldUpper_of_neg x (lt_of_not_ge h)]
    refine ⟨?_,?_⟩
    · simpa only [mem_closedBall,dist_zero_right,(reflection (0:SpatialIndex)).norm_map] using hx
    · change 0≤reflection (0:SpatialIndex) x 0
      rw [reflection_apply_normal]; linarith

/-- The odd extension of a possibly discontinuous scalar load is dominated
by the continuous folded upper envelope. No matching face value of the load is required. -/
theorem radius_for_odd_source (R : ℝ) (hR : 0<R) (G : SpatialPoint → ℝ)
    (hG : ContinuousOn G (closedBall 0 (2*R) ∩ closedUpperHalfSpace (0:SpatialIndex)))
    (e : ℝ) (he : 0<e) :
    ∃ d>0, ∀ {r L : ℝ}, r<d → ∀ (K : LocalTestKernel r L) (q : SpatialPoint → ℝ),
    (∀ y∈closedBall (0:SpatialPoint) (2*R), 0<y 0 → |q y|≤G y) →
    ∀ x∈closedBall (0:SpatialPoint) R, 0≤x 0 →
      |K.avg (signedExtension 0 (-1) q) x|≤G x+e := by
  obtain ⟨d,hd,hbound⟩ := LocalTestKernel.radius_for_continuous_envelope 0 R hR (G ∘ foldUpper)
    (hG.comp foldUpper_continuous.continuousOn (foldUpper_maps_closed_ball _)) e he
  refine ⟨d,hd,?_⟩
  intro r L hr K q hq x hx hxp
  have hface : ∀ᵐ y : SpatialPoint ∂volume, y 0≠0 := by
    rw [ae_iff]; simpa only [not_not] using volume_interface (0:SpatialIndex)
  have bound : ∀ᵐ y ∂volume, y∈closedBall (0:SpatialPoint) (2*R) →
      |signedExtension 0 (-1) q y|≤(G ∘ foldUpper) y := by
    filter_upwards [hface] with y hy hyb
    by_cases hp : 0≤y 0
    · simpa only [Function.comp_apply,foldUpper_of_nonneg y hp,signedExtension_of_nonneg 0 _ _ hp]
        using hq y hyb (lt_of_le_of_ne hp (Ne.symm hy))
    · have hn := lt_of_not_ge hp
      have hfold := foldUpper_maps_closed_ball (2*R) hyb
      rw [foldUpper_of_neg y hn] at hfold
      have hree : 0<reflection 0 y 0 := by rw [reflection_apply_normal]; linarith
      simpa only [Function.comp_apply,foldUpper_of_neg y hn,signedExtension_of_neg 0 _ _ hn,neg_one_mul,abs_neg]
        using hq (reflection 0 y) hfold.1 hree
  simpa only [Function.comp_apply,foldUpper_of_nonneg x (show 0≤x 0 by assumption)] using
    hbound hr K (signedExtension 0 (-1) q) bound x hx

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.radius_for_odd_source


