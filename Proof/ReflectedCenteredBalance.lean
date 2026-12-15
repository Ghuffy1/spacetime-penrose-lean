module
public import CenteredFaceTrace
public import WeakGradientReflectedEntries
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section
namespace JSPPenrose.OuterFace
open Set Filter Metric MeasureTheory NeumannReflection FixedProfileJet
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff

def entrySign (i k : SpatialIndex) : ℝ := reflectionSign 0 i*reflectionSign 0 k
def reflectedEntries (a : CoefficientEntries) : CoefficientEntries :=
  fun i k => signedExtension 0 (entrySign i k) (a i k)
def reflectedEntryPartials (a : CoefficientEntries) : CoefficientEntries :=
  fun i k => signedExtension 0 (entrySign i k*reflectionSign 0 k) (partialD k (a i k))
def reflectedDrift (b : FluxEntries) : FluxEntries := fun k => signedExtension 0 (-reflectionSign 0 k) (b k)
def reflectedDriftPartials (b : FluxEntries) : FluxEntries :=
  fun k => signedExtension 0 ((-reflectionSign 0 k)*reflectionSign 0 k) (partialD k (b k))
def coordinateFluxVector (a : CoefficientEntries) (b : FluxEntries) (z : SpatialPoint → ℝ) (y : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun k => (∑ i, a i k y*partialD i z y)+b k y)

theorem odd_c1_global (z : SpatialPoint → ℝ) (hz : ContDiff ℝ 1 z) (hzero : ∀ x : SpatialPoint, x 0=0 → z x=0) :
    let Z := signedExtension 0 (-1) z
    ContDiff ℝ 1 Z ∧ (∀ x, Z (reflection 0 x)= -Z x) ∧
      ∀ i x, partialD i Z x=signedExtension 0 (-reflectionSign 0 i) (partialD i z) x := by
  intro Z
  have ballreg (r : ℝ) := odd_gradient_on_ball_of_c1 r z hz.contDiffOn (fun x _ h => hzero x h)
  have mem (x : SpatialPoint) : x∈ball (0:SpatialPoint) (‖x‖+1) := by simp
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (ballreg _).1.contDiffAt (isOpen_ball.mem_nhds (mem x))),?_,?_⟩
  · intro x
    rcases lt_trichotomy (x 0) 0 with hn | hp | hu
    · rw [show Z x=(-1)*z (reflection 0 x) from signedExtension_of_neg 0 _ _ hn]
      rw [show Z (reflection 0 x)=z (reflection 0 x) from signedExtension_of_nonneg 0 _ _ (by rw [reflection_apply_normal]; linarith)]
      ring
    · rw [reflection_fix_of_normal_zero 0 x hp]
      simp [Z,signedExtension_of_nonneg 0 _ _ hp.ge,hzero x hp]
    · rw [show Z x=z x from signedExtension_of_nonneg 0 _ _ hu.le]
      rw [show Z (reflection 0 x)=(-1)*z (reflection 0 (reflection 0 x)) from signedExtension_of_neg 0 _ _ (by rw [reflection_apply_normal]; linarith),reflection_involutive]
      ring
  · intro i x
    have h := congrArg (fun y : SpatialPoint => y i) ((ballreg _).2 x (mem x))
    simpa only [Z,oddVector_apply,gradient_coordinate_apply,←partialD_eq_partialDerivative] using h

theorem upper_flux_reflected_centered_trace (a : CoefficientEntries) (b : FluxEntries)
    (z S : SpatialPoint → ℝ) (r : ℝ)
    (ha : ∀ i k, ContDiff ℝ 1 (a i k)) (hca : ∀ i k, HasCompactSupport (a i k))
    (hb : ∀ k, ContDiff ℝ 1 (b k)) (hcb : ∀ k, HasCompactSupport (b k))
    (hz : ContDiff ℝ 1 z) (hzero : ∀ x : SpatialPoint, x 0=0 → z x=0)
    (hface : ∀ x : SpatialPoint, x 0=0 → ∀ i k, a i k x=entrySign i k*a i k x)
    (hS : Integrable S volume)
    (hF₂ : MemLp (coordinateFluxVector a b z) 2 (volume.restrict (ball 0 r ∩ upperHalfSpace 0)))
    (hS₂ : MemLp S 2 (volume.restrict (ball 0 r ∩ upperHalfSpace 0)))
    (hw : ∀ t : SpatialPoint → ℝ, IsTestFn (ball 0 r ∩ upperHalfSpace 0) t →
      (∫ y in ball 0 r ∩ upperHalfSpace 0, inner ℝ (coordinateFluxVector a b z y) (gradient t y)) =
        ∫ y in ball 0 r ∩ upperHalfSpace 0, -S y*t y) :
    centeredWeakTraceOn (reflectedEntries a) (reflectedEntryPartials a) (signedExtension 0 (-1) z)
      (signedExtension 0 (-1) (weakSecondLoad a b z S)) (ball 0 r) := by
  let Z := signedExtension 0 (-1) z
  let B := ball (0:SpatialPoint) r
  let A := reflectedEntries a
  let D := reflectedEntryPartials a
  let b' := reflectedDrift b
  let d' := reflectedDriftPartials b
  let S' := signedExtension 0 (-1) S
  have Zreg := odd_c1_global z hz hzero
  have odd := Zreg.2.2
  have hsgn (i k : SpatialIndex) : entrySign i k*(-reflectionSign 0 i) = -reflectionSign 0 k := by
    rw [entrySign,show reflectionSign 0 i * reflectionSign 0 k * -reflectionSign 0 i =
      -(reflectionSign 0 i*reflectionSign 0 i)*reflectionSign 0 k by ring, reflectionSign_mul_self]; ring
  have dsgn (i k : SpatialIndex) : (-reflectionSign 0 i)*(entrySign i k*reflectionSign 0 k) = -1 := by
    rw [entrySign,show (-reflectionSign 0 i)*(reflectionSign 0 i*reflectionSign 0 k*reflectionSign 0 k) =
      -(reflectionSign 0 i*reflectionSign 0 i)*(reflectionSign 0 k*reflectionSign 0 k) by ring,
      reflectionSign_mul_self,reflectionSign_mul_self]; ring
  have bsign (k : SpatialIndex) : (-reflectionSign 0 k)*reflectionSign 0 k = -1 := by
    rw [neg_mul,reflectionSign_mul_self]
  have flux (x : SpatialPoint) (k : SpatialIndex) : (∑ i,A i k x*partialD i Z x)+b' k x =
      oddVector 0 (coordinateFluxVector a b z) x k := by
    rw [oddVector_apply]
    by_cases h : 0≤x 0
    · simp only [Z,odd,A,b',reflectedEntries,reflectedDrift,signedExtension_of_nonneg 0 _ _ h,
        coordinateFluxVector,WithLp.ofLp_toLp]
    · have hlt := lt_of_not_ge h
      simp only [Z,odd,A,b',reflectedEntries,reflectedDrift,signedExtension_of_neg 0 _ _ hlt,
        coordinateFluxVector,WithLp.ofLp_toLp,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [←hsgn i k]
      ring
  have src : signedExtension 0 (-1) (weakSecondLoad a b z S) =
      fun x => S' x - ∑ k, ((∑ i, partialD i Z x*D i k x)+d' k x) := by
    funext x
    by_cases h : 0≤x 0
    · simp only [Z,odd,D,d',S',reflectedEntryPartials,reflectedDriftPartials,signedExtension_of_nonneg 0 _ _ h,weakSecondLoad]
    · have hlt := lt_of_not_ge h
      simp only [Z,odd,D,d',S',reflectedEntryPartials,reflectedDriftPartials,signedExtension_of_neg 0 _ _ hlt,
        weakSecondLoad,mul_sub,Finset.mul_sum,mul_add,bsign]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [←dsgn i k]
      ring
  have full := odd_weak_flux_from_upper_tests r _ (fun x => -S x) hF₂ hS₂.neg hw
  have wfull : kernelWeakEquation A b' Z S' B := by
    intro t ht hc hsup
    have test : IsTestFn B t := ⟨ht,hc,hsup⟩
    have key := full t test
    have hterm (k : SpatialIndex) : IntegrableOn (fun x => oddVector 0 (coordinateFluxVector a b z) x k*partialD k t x) B volume :=
      ((oddVector_memLp _ _ hF₂).eval_piLp k).integrable_mul (test.memLp_partialD k)
    have hright (x : SpatialPoint) : signedExtension 0 (-1) (fun y => -S y) x = -S' x := by
      by_cases h : 0≤x 0 <;> simp [S',signedExtension,h]
    simp_rw [hright,neg_mul,integral_neg] at key
    simp_rw [flux]
    calc
      _ = ∑ k,∫ x in B,oddVector 0 (coordinateFluxVector a b z) x k*partialD k t x := by
        apply Finset.sum_congr rfl
        intro k _
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hd : partialD k t x=0 := by
          by_contra hn
          exact hx (hsup (tsupport_partialD_subset k t (subset_tsupport _ hn)))
        rw [hd,mul_zero]
      _ = ∫ x in B, inner ℝ (oddVector 0 (coordinateFluxVector a b z) x) (gradient t x) := by
        rw [←integral_finsetSum _ (fun k _ => hterm k)]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by simp only [PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply,
          partialD_eq_partialDerivative,mul_comm])
      _ = _ := key.trans (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have h : t x=0 := by by_contra hn; exact hx (hsup (subset_tsupport _ hn))
        rw [h,mul_zero])))
  have integ (g : SpatialPoint → ℝ) (sign : ℝ) (hg : Integrable g volume) :
      Integrable (signedExtension 0 sign g) volume := integrable_signedExtension 0 sign hg.integrableOn
  rw [src]
  apply centered_trace_of_weak_partials A D b' d' Z S' B Zreg.1 (integ _ _ hS)
    (fun i k => integ _ _ ((ha i k).continuous.integrable_of_hasCompactSupport (hca i k)))
    (fun i k => integ _ _ (((ha i k).continuous_partialD (by simp) k).integrable_of_hasCompactSupport ((hca i k).partialD k)))
    (fun k => integ _ _ ((hb k).continuous.integrable_of_hasCompactSupport (hcb k)))
    (fun k => integ _ _ (((hb k).continuous_partialD (by simp) k).integrable_of_hasCompactSupport ((hcb k).partialD k))) wfull
  · intro i k t ht hc _
    exact signed_partial_integral k (entrySign i k) (a i k) t (ha i k) (hca i k) ht hc (fun _ x hx => hface x hx i k)
  · intro k t ht hc _
    apply signed_partial_integral k (-reflectionSign 0 k) (b k) t (hb k) (hcb k) ht hc
    rintro rfl x _
    simp [reflectionSign]

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.upper_flux_reflected_centered_trace
