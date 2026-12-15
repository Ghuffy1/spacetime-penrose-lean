module
public import SignedFaceIntegration
public import WeakGradientLipschitz
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace JSPPenrose.OuterFace
open MeasureTheory Set Filter Metric NeumannReflection FixedProfileJet
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open scoped Topology ContDiff

/-- Convert the reflected divergence balance to its nondivergence trace in
distributions. This only uses the weak derivatives in the divergence
directions. -/
theorem centered_trace_of_weak_partials (a da : CoefficientEntries) (b db : FluxEntries)
    (z S : SpatialPoint → ℝ) (U : Set SpatialPoint)
    (hz : ContDiff ℝ 1 z) (hS : Integrable S volume)
    (ha : ∀ i k, Integrable (a i k) volume) (hda : ∀ i k, Integrable (da i k) volume)
    (hb : ∀ k, Integrable (b k) volume) (hdb : ∀ k, Integrable (db k) volume)
    (hweak : kernelWeakEquation a b z S U)
    (hAparts : ∀ i k (t : SpatialPoint → ℝ), ContDiff ℝ (⊤:ℕ∞) t → HasCompactSupport t → tsupport t⊆U →
      (∫ y,a i k y*partialD k t y) = -∫ y,da i k y*t y)
    (hbparts : ∀ k (t : SpatialPoint → ℝ), ContDiff ℝ (⊤:ℕ∞) t → HasCompactSupport t → tsupport t⊆U →
      (∫ y,b k y*partialD k t y) = -∫ y,db k y*t y) :
    centeredWeakTraceOn a da z (fun y => S y - ∑ k, ((∑ i, partialD i z y*da i k y)+db k y)) U := by
  intro t ht htK hs c
  let v := fun i => partialD i z
  let T := fun k => partialD k t
  have hvc (i) : Continuous (v i) := hz.continuous_partialD (by simp) i
  have htc (k) : Continuous (T k) := ht.continuous_partialD (by simp) k
  have hproduct (f g : SpatialPoint → ℝ) (hf : Integrable f volume) (hg : Continuous g) (hgK : HasCompactSupport g) :
      Integrable (fun y => f y*g y) volume := by
    simpa only [integrableOn_univ] using integrable_mul_test (domain:=univ) hf.integrableOn hg hgK
  have hAt (i k) := hproduct (a i k) (T k) (ha i k) (htc k) (htK.partialD k)
  have hdAt (i k) := hproduct (da i k) t (hda i k) ht.continuous htK
  have hbt (k) := hproduct (b k) (T k) (hb k) (htc k) (htK.partialD k)
  have hdbt (k) := hproduct (db k) t (hdb k) ht.continuous htK
  have hst := hproduct S t hS ht.continuous htK
  have hva (i k) : Integrable (fun y => v i y*a i k y*T k y) volume := by
    simpa only [mul_left_comm,mul_assoc] using hproduct (a i k) (fun y => v i y*T k y)
      (ha i k) ((hvc i).mul (htc k)) ((htK.partialD k).mul_left)
  have hvd (i k) : Integrable (fun y => v i y*da i k y*t y) volume := by
    simpa only [mul_left_comm,mul_assoc] using hproduct (da i k) (fun y => v i y*t y)
      (hda i k) ((hvc i).mul ht.continuous) htK.mul_left
  have hcell (i k : SpatialIndex) :
      ((∫ y,(v i y-c i)*a i k y*T k y)+(∫ y,(v i y-c i)*da i k y*t y)) =
      (∫ y,v i y*a i k y*T k y)+(∫ y,v i y*da i k y*t y) := by
    simp_rw [sub_mul,show ∀ y,c i*a i k y*T k y=c i*(a i k y*T k y) from fun _ => mul_assoc ..,
      show ∀ y,c i*da i k y*t y=c i*(da i k y*t y) from fun _ => mul_assoc ..]
    rw [integral_sub (hva i k) ((hAt i k).const_mul _),integral_sub (hvd i k) ((hdAt i k).const_mul _),
      integral_const_mul,integral_const_mul]
    have h := hAparts i k t ht htK hs
    change (∫ y,a i k y*T k y) = -∫ y,da i k y*t y at h
    rw [h]; ring
  have hvSum (k) : Integrable (fun y => ∑ i,v i y*a i k y*T k y) volume :=
    integrable_finsetSum _ (fun i _ => hva i k)
  have hdSum (k) : Integrable (fun y => ∑ i,v i y*da i k y*t y) volume :=
    integrable_finsetSum _ (fun i _ => hvd i k)
  have hflux (k : SpatialIndex) :
      (∫ y,((∑ i,a i k y*v i y)+b k y)*T k y) =
      (∑ i,∫ y,v i y*a i k y*T k y) - ∫ y, db k y*t y := by
    simp_rw [add_mul,Finset.sum_mul,show ∀ y i,a i k y*v i y=v i y*a i k y from fun _ _ => mul_comm ..]
    rw [integral_add (hvSum k) (hbt k),integral_finsetSum _ (fun i _ => hva i k)]
    exact congrArg (_+·) (hbparts k t ht htK hs)
  have hweak' := hweak t ht htK hs
  change (∑ k,∫ y,((∑ i,a i k y*v i y)+b k y)*T k y) = -∫ y,S y*t y at hweak'
  simp_rw [hflux, Finset.sum_sub_distrib] at hweak'
  change (∫ y,(S y-∑ k,((∑ i,v i y*da i k y)+db k y))*t y)=
      -∑ k,∑ i,((∫ y,(v i y-c i)*a i k y*T k y)+(∫ y,(v i y-c i)*da i k y*t y))
  simp_rw [hcell,sub_mul,Finset.sum_mul,add_mul,Finset.sum_mul]
  have hrow (k) : Integrable (fun y => (∑ i,v i y*da i k y*t y)+db k y*t y) volume := (hdSum k).add (hdbt k)
  have hall : Integrable (fun y => ∑ k,((∑ i,v i y*da i k y*t y)+db k y*t y)) volume :=
    integrable_finsetSum Finset.univ (fun k _ => hrow k)
  rw [integral_sub hst hall,integral_finsetSum _ (fun k _ => hrow k)]
  simp_rw [integral_add (hdSum _) (hdbt _), integral_finsetSum _ (fun i _ => hvd i _),Finset.sum_add_distrib]
  linarith only [hweak']

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.centered_trace_of_weak_partials
