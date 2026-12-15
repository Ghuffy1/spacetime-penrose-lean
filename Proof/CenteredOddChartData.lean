module
public import ReflectedCenteredBalance
public import PhysicalOuterFaceHolder
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace JSPPenrose.OuterFace
open Set Filter Metric MeasureTheory NeumannReflection FixedProfileJet CompactFlatHessian FixedAxisFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff

theorem exists_centered_odd_chart_data (R : ℝ) (hR : 0<R) {U : Set SpatialPoint}
    (ho : IsOpen U) (hsub : closedBall (0:SpatialPoint) (8*R)⊆U)
    (a : CoefficientEntries) (b : FluxEntries) (z S : SpatialPoint → ℝ)
    (ha : ∀ i k, ContDiffOn ℝ 1 (a i k) U) (hb : ∀ k, ContDiffOn ℝ 1 (b k) U)
    (hz : ContDiffOn ℝ 1 z U) (hS : ContinuousOn S U)
    (hface : ∀ x∈U, x 0=0 → ∀ i k,a i k x=entrySign i k*a i k x)
    (hzero : ∀ x∈U, x 0=0 → z x=0)
    (hw : ∀ t : SpatialPoint → ℝ, IsTestFn (ball 0 (4*R) ∩ upperHalfSpace 0) t →
      (∫ y in ball 0 (4*R) ∩ upperHalfSpace 0, inner ℝ (coordinateFluxVector a b z y) (gradient t y)) =
        ∫ y in ball 0 (4*R) ∩ upperHalfSpace 0, -S y*t y) :
    ∃ A D : CoefficientEntries, ∃ Z : SpatialPoint → ℝ, ∃ N≥(0:ℝ),
      centeredWeakTraceOn A D Z (signedExtension 0 (-1) (weakSecondLoad a b z S)) (ball 0 (4*R)) ∧
      (∀ i k, ContinuousOn (A i k) (closedBall 0 (2*R))) ∧
      (∀ i k, AEStronglyMeasurable (D i k) volume) ∧ ContDiff ℝ 1 Z ∧
      (∀ x, Z (reflection 0 x)=(-1)*Z x) ∧
      (∀ x∈closedBall (0:SpatialPoint) (2*R), ∀ y∈closedBall (0:SpatialPoint) (2*R),
        ∀ i k, |A i k x-A i k y|≤N*dist x y) ∧
      (∀ i k, ∀ᵐ y ∂volume, y∈closedBall (0:SpatialPoint) (2*R) → |D i k y|≤N) ∧
      (∀ x∈closedBall (0:SpatialPoint) (2*R), 0≤x 0 →
        Z x=z x ∧ (∀ i,partialD i Z x=partialD i z x) ∧ ∀ i k, A i k x=a i k x) := by
  let B := ball (0:SpatialPoint) (4*R)
  let O := B∩upperHalfSpace (0:SpatialIndex)
  obtain ⟨_,_,hcut⟩ := exists_concentric_second_order_cutoff
  obtain ⟨η,hη,_,hs,hone,_,_,_⟩ := hcut (0:SpatialPoint) (by positivity : 0≤4*R) (by linarith : 4*R<8*R)
  have hcη : HasCompactSupport η := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  let ext := fun (g : SpatialPoint → ℝ) (x : SpatialPoint) => η x*g x
  have smooth {n : ℕ∞} (g : SpatialPoint → ℝ) (hg : ContDiffOn ℝ n g U) : ContDiff ℝ n (ext g) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈tsupport η
    · exact (hη.contDiffAt.of_le (by simp)).mul (hg.contDiffAt (ho.mem_nhds (hsub (hs hx))))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [ext,hy]
  have cext (g : SpatialPoint → ℝ) : HasCompactSupport (ext g) := hcη.mul_right
  have germ (g : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x∈closedBall (0:SpatialPoint) (4*R)) :
      ext g=ᶠ[𝓝 x] g := by
    filter_upwards [hone x hx] with y hy
    simp [ext,hy]
  have jet (g : SpatialPoint → ℝ) (i) (x : SpatialPoint) (hx : x∈closedBall (0:SpatialPoint) (4*R)) :
      partialD i (ext g) x=partialD i g x := by simp only [partialD,(germ g x hx).fderiv_eq]
  let a₁ : CoefficientEntries := fun i k => ext (a i k)
  let b₁ : FluxEntries := fun k => ext (b k)
  let z₁ := ext z
  let S₁ := ext S
  have hcS : Continuous S₁ := (smooth S ((contDiffOn_zero).mpr hS)).continuous
  have hcZ : ContDiff ℝ 1 z₁ := smooth z hz
  have hA (i k) : ContDiff ℝ 1 (a₁ i k) := smooth _ (ha i k)
  have hB (k) : ContDiff ℝ 1 (b₁ k) := smooth _ (hb k)
  have faceA (x : SpatialPoint) (hx : x 0=0) (i k : SpatialIndex) : a₁ i k x=entrySign i k*a₁ i k x := by
    by_cases h : x∈tsupport η
    · change η x*a i k x=entrySign i k*(η x*a i k x)
      linear_combination η x * (hface x (hsub (hs h)) hx i k)
    · simp [a₁,ext,image_eq_zero_of_notMem_tsupport h]
  have faceZ (x : SpatialPoint) (hx : x 0=0) : z₁ x=0 := by
    by_cases h : x∈tsupport η
    · simp [z₁,ext,hzero x (hsub (hs h)) hx]
    · simp [z₁,ext,image_eq_zero_of_notMem_tsupport h]
  have eqflux (x : SpatialPoint) (hx : x∈O) : coordinateFluxVector a₁ b₁ z₁ x=coordinateFluxVector a b z x := by
    have hh := ball_subset_closedBall hx.1
    ext i
    simp only [coordinateFluxVector,WithLp.ofLp_toLp,a₁,b₁,z₁,jet _ _ x hh,fun g => (germ g x hh).self_of_nhds]
  have hO : MeasurableSet O := measurableSet_ball.inter (measurableSet_upperHalfSpace 0)
  have hweak (t : SpatialPoint → ℝ) (ht : IsTestFn O t) :
      (∫ y in O, inner ℝ (coordinateFluxVector a₁ b₁ z₁ y) (gradient t y))= ∫ y in O,-S₁ y*t y := by
    apply Eq.trans _ ((hw t ht).trans ?_)
    · exact setIntegral_congr_fun hO (fun x hx => by rw [eqflux x hx])
    · exact setIntegral_congr_fun hO (fun x hx => by rw [show S₁ x=S x from (germ S x (ball_subset_closedBall hx.1)).self_of_nhds])
  have cF : Continuous (coordinateFluxVector a₁ b₁ z₁) := by
    apply (PiLp.continuous_toLp 2 (fun _ : SpatialIndex => ℝ)).comp
    exact continuous_pi fun k => (continuous_finsetSum _ (fun i _ => (hA i k).continuous.mul (hcZ.continuous_partialD (by simp) i))).add (hB k).continuous
  have hm := Measure.restrict_mono (μ:=volume) (ν:=volume) (show O⊆B from inter_subset_left) le_rfl
  have F₂ : MemLp (coordinateFluxVector a₁ b₁ z₁) 2 (volume.restrict O) :=
    (memLp_on_inner_ball (U:=univ) cF.continuousOn 0 (4*R) (subset_univ _)).mono_measure hm
  have S₂ : MemLp S₁ 2 (volume.restrict O) := (hcS.memLp_of_hasCompactSupport (cext S)).mono_measure Measure.restrict_le_self
  have w := upper_flux_reflected_centered_trace a₁ b₁ z₁ S₁ (4*R) hA (fun i k => cext _) hB (fun k => cext _)
    hcZ faceZ faceA (hcS.integrable_of_hasCompactSupport (cext S)) F₂ S₂ hweak
  have qeq (x : SpatialPoint) (hx : x∈closedBall (0:SpatialPoint) (4*R)) :
      weakSecondLoad a₁ b₁ z₁ S₁ x=weakSecondLoad a b z S x := by
    simp only [weakSecondLoad,a₁,b₁,z₁,S₁,jet _ _ x hx,(germ S x hx).self_of_nhds]
  have sign (i k : SpatialIndex) : entrySign i k=1 ∨ entrySign i k= -1 := by
    by_cases hi : i=0 <;> by_cases hk : k=0 <;> simp [entrySign,reflectionSign,hi,hk]
  obtain ⟨N,hN,cA,mD,lip,db⟩ := reflected_entries_commutator_budgets 0 0 (by simp) (2*R) (by positivity)
    a₁ entrySign sign hA (fun x _ hx => faceA x hx)
  obtain ⟨cz,par,dz⟩ := odd_c1_global z₁ hcZ faceZ
  refine ⟨reflectedEntries a₁,reflectedEntryPartials a₁,signedExtension 0 (-1) z₁,N,hN,?_,cA,mD,cz,
    fun x => by simpa only [neg_one_mul] using par x,lip,db,?_⟩
  · intro t ht hc hsup c
    apply Eq.trans _ (w t ht hc hsup c)
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    by_cases hx : x∈B
    · have hxr : reflection 0 x∈B := by simpa only [B,mem_ball,dist_zero_right,(reflection 0).norm_map] using hx
      by_cases h : 0≤x 0
      · simp only [signedExtension_of_nonneg 0 _ _ h,qeq _ (ball_subset_closedBall hx)]
      · simp only [signedExtension_of_neg 0 _ _ (lt_of_not_ge h),qeq _ (ball_subset_closedBall hxr)]
    · have h : t x=0 := by by_contra hn; exact hx (hsup (subset_tsupport _ hn))
      simp [h]
  · intro x hx pos
    have hh : x∈closedBall (0:SpatialPoint) (4*R) := closedBall_subset_closedBall (by linarith only [hR]) hx
    refine ⟨(signedExtension_of_nonneg 0 _ _ pos).trans (germ z x hh).self_of_nhds,?_,?_⟩
    · intro i
      rw [dz,signedExtension_of_nonneg 0 _ _ pos]
      exact jet _ _ _ hh
    · intro i k
      exact (signedExtension_of_nonneg 0 _ _ pos).trans (germ _ x hh).self_of_nhds

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.exists_centered_odd_chart_data
