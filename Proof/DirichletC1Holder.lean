module
public import OddDirichletC1
public import JSPPenrose.NaturalGrowthHolderRepresentative
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace JSPPenrose.OuterFace
open Filter MeasureTheory Metric Set NeumannReflection
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

/-- The true scalar with zero Dirichlet trace has a common Hölder bound up to the face. Only the upper half-ball PDE is tested, and individual L² data have no prescribed uniform bound. -/
theorem natural_growth_dirichlet_holder_of_c1
    (ρ E β κ K L Q V r : ℝ)
    (hρ : 0<ρ) (hρ1 : ρ≤1) (hE : 0≤E) (hβ : 0<β) (hβ2 : β≤2)
    (hκ : 0<κ) (hK : 0≤K) (hL : 0≤L) (hQ : 0≤Q) (hV : 0≤V) (hr : 0<r) (hrρ : 4*r≤ρ) :
    ∃ γ > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
      (z S H : SpatialPoint → ℝ),
      let B := ball (0:SpatialPoint) r
      let O := B ∩ upperHalfSpace 0
      ContDiffOn ℝ 1 z B → (∀ x∈B, x 0=0 → z x=0) →
      Measurable (O.indicator A) → MemLp b 2 (volume.restrict O) →
      MemLp (gradient z) 2 (volume.restrict O) → MemLp S 2 (volume.restrict O) →
      IntegrableOn H O volume → Measurable (O.indicator H) →
      (∀ x∈O, ‖A x‖≤K ∧ (∀ v, κ*‖v‖^2 ≤ inner ℝ (A x v) v) ∧ ‖b x‖≤L ∧
        |z x|≤V ∧ 0≤H x ∧ |S x|≤Q*(1+‖gradient z x‖^2)+H x) →
      (∀ t : SpatialPoint → ℝ, IsTestFn O t →
        (∫ y in O, inner ℝ (A y (gradient z y)+b y) (gradient t y)) = ∫ y in O, -S y*t y) →
      (∀ x∈O, ∀ t, 0<t → t≤2*ρ → (∫⁻ y in closedBall x t ∩ upperHalfSpace 0, ENNReal.ofReal (H y)) ≤
        ENNReal.ofReal (E*t^(1+β))) →
      ∀ x∈ball (0:SpatialPoint) (r/2), 0≤x 0 → ∀ y∈ball (0:SpatialPoint) (r/2), 0≤y 0 →
        |z y-z x| ≤ C * dist y x^γ := by
  classical
  obtain ⟨γ,hγ,C,hC,regular⟩ := exists_uniform_natural_growth_holder_representative
    ρ (2*(E*2^(1+β))) β κ K L Q V r hρ hρ1 (by positivity) hβ hβ2 hκ hK hL hQ hV hr hrρ
  refine ⟨γ,hγ,C,hC,?_⟩
  intro A b z S H B O hz h0 hA hb hd hs hH hm upper eq mass
  let σ := signedExtension (0:SpatialIndex) (-1)
  let q := σ z
  let D := oddVector 0 (gradient z)
  let d := oddVector 0 b
  let P := O.indicator A
  let A' := reflectedCoefficient 0 P
  let s := fun x => -(σ (fun y => -S y) x)
  let m := evenExtension 0 (O.indicator H)
  have ho : MeasurableSet O := measurableSet_ball.inter (measurableSet_upperHalfSpace 0)
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_of_le (volume.restrict B)
    (Measure.restrict_mono inter_subset_left le_rfl)
  have hq := odd_gradient_on_ball_of_c1 r z hz h0
  have hqreg : ContDiffOn ℝ 1 q B := hq.1
  have hqm : Measurable (B.indicator q) := hqreg.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hD : MemLp D 2 (volume.restrict B) := oddVector_memLp r _ hd
  have hbd : MemLp d 2 (volume.restrict B) := oddVector_memLp r b hb
  let drift := hbd.toLp d
  have driftEq : (drift : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict B] d := hbd.coeFn_toLp
  have hw := hasWeakFDerivOn_fderiv (Ω:=⟨B,isOpen_ball⟩) (μ:=volume) hqreg
  have hcut : B.indicator q =ᵐ[volume.restrict B] q :=
    (ae_restrict_mem measurableSet_ball).mono (fun x hx => indicator_of_mem hx q)
  have weak : HasWeakFDerivOn ⟨B,isOpen_ball⟩ (B.indicator q) (fun y => innerSL ℝ (D y)) volume := by
    apply hw.congr_ae hcut.symm
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    ext v
    change (fderiv ℝ q x) v = inner ℝ (D x) v
    change (fderiv ℝ q x) v = inner ℝ (oddVector 0 (gradient z) x) v
    rw [← hq.2 x hx]
    exact inner_gradient_left.symm
  have PSM : AEStronglyMeasurable A (volume.restrict O) :=
    hA.aestronglyMeasurable.congr ((ae_restrict_mem ho).mono (fun y hy => indicator_of_mem hy A))
  have hP : MemLp (fun x => A x (gradient z x)) 2 (volume.restrict O) :=
    hd.of_le_mul (c:=K) ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (PSM.prodMk hd.aestronglyMeasurable)) ((ae_restrict_mem ho).mono fun x hx =>
        ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (upper x hx).1 (norm_nonneg _)))
  have principalEq (x : SpatialPoint) (hx : x∈O) : P x=A x := indicator_of_mem hx A
  have eq' (t : SpatialPoint → ℝ) (ht : IsTestFn O t) :
      (∫ y in O, inner ℝ (P y (gradient z y)+b y) (gradient t y)) = ∫ y in O, -S y*t y := by
    exact (setIntegral_congr_fun ho (fun y hy => by rw [principalEq y hy])).trans (eq t ht)
  have fluxP : MemLp (fun y => P y (gradient z y)+b y) 2 (volume.restrict O) :=
    (hP.add hb).ae_eq ((ae_restrict_mem ho).mono fun y hy => by simp [principalEq y hy])
  have full := odd_weak_flux_from_upper_tests r _ _ fluxP hs.neg eq'
  have full' (t : testFunctions B) :
      (∫ y in B, inner ℝ (A' y (D y)+drift y) (gradient (t : SpatialPoint → ℝ) y)) =
      ∫ y in B, -s y*(t : SpatialPoint → ℝ) y := by
    calc
      _ = ∫ y in B, inner ℝ (oddVector 0 (fun x => P x (gradient z x)+b x) y)
          (gradient (t : SpatialPoint → ℝ) y) := by
        apply integral_congr_ae
        filter_upwards [driftEq] with y hy
        rw [hy, oddVector_linear_flux]
      _ = _ := by simpa only [s,σ,neg_neg,Pi.neg_def,B] using full t t.prop
  have upper' : ∀ᵐ x ∂volume.restrict O, x∈O := ae_restrict_mem ho
  have transfer := ae_reflected_half_ball (0:SpatialIndex) 0 (by simp) r _ upper'
  have bounds : ∀ᵐ x ∂volume.restrict B,
      ‖A' x‖≤K ∧ (∀ v, κ*‖v‖^2 ≤ inner ℝ (A' x v) v) ∧ ‖drift x‖≤L ∧
      |B.indicator q x|≤V ∧ 0≤m x ∧ |s x|≤Q*(1+‖D x‖^2)+m x := by
    filter_upwards [transfer,driftEq,hcut] with x hx hdr hqcut
    rw [hdr,hqcut]
    by_cases hp : 0≤x 0
    · rw [ite_eq_left hp] at hx
      simpa only [A',reflectedCoefficient,ite_eq_left hp,principalEq x hx,d,oddVector,q,σ,
        signedExtension_of_nonneg 0 _ _ hp,m,evenExtension,indicator_of_mem hx,s,neg_neg,D] using upper x hx
    · have hn := lt_of_not_ge hp
      rw [ite_eq_right hp] at hx
      have h := upper _ hx
      have hnorm : ‖conjugateCoefficient 0 (A (reflection 0 x))‖≤K := by
        apply ContinuousLinearMap.opNorm_le_bound _ hK
        intro v
        rw [conjugateCoefficient_apply,(reflection (0:SpatialIndex)).norm_map]
        exact ((A _).le_opNorm _).trans (by rw [(reflection (0:SpatialIndex)).norm_map]; exact mul_le_mul_of_nonneg_right h.1 (norm_nonneg _))
      simpa only [A',reflectedCoefficient,ite_eq_right hp,principalEq _ hx,d,oddVector,q,σ,
        signedExtension_of_neg 0 _ _ hn,m,evenExtension,indicator_of_mem hx,s,D,one_mul,neg_one_mul,
        neg_neg,abs_neg,norm_neg,(reflection (0:SpatialIndex)).norm_map] using
        (show ‖conjugateCoefficient 0 (A (reflection 0 x))‖≤K ∧
          (∀ v, κ*‖v‖^2 ≤ inner ℝ (conjugateCoefficient 0 (A (reflection 0 x)) v) v) ∧
          ‖b (reflection 0 x)‖≤L ∧ |z (reflection 0 x)|≤V ∧ 0≤H (reflection 0 x) ∧
          |S (reflection 0 x)|≤Q*(1+‖gradient z (reflection 0 x)‖^2)+H (reflection 0 x) from
          ⟨hnorm,conjugateCoefficient_coercive 0 _ κ h.2.1,h.2.2⟩)
  have hs' : Integrable s (volume.restrict B) :=
    ((memLp_signedExtension_on_ball 0 (-1) r (0:SpatialPoint) (by simp) hs.neg).integrable (by norm_num)).neg
  have hH' : IntegrableOn (O.indicator H) O volume :=
    hH.congr ((ae_restrict_mem ho).mono (fun _ hx => (indicator_of_mem hx H).symm))
  have mh : IntegrableOn m B volume := integrableOn_evenExtension_ball 0 0 (by simp) r _ hH'
  obtain ⟨rep,hrep,heq,_,hmod⟩ := regular 0 A' (reflectedCoefficient_measurable 0 _ hA).aestronglyMeasurable
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2.1) drift (B.indicator q) D s m
    weak hqm hD hs' mh (signed_measurable 1 hm) (bounds.mono fun _ h => h.2.2.2.2.1) full'
    (bounds.mono fun _ h => h.2.2.2.1) (bounds.mono fun _ h => h.2.2.2.2.2) (bounds.mono fun _ h => h.2.2.1)
    (odd_face_source_mass r ρ E β hE H hm mass)
  have sub : ball (0:SpatialPoint) (r/2)⊆B := ball_subset_ball (by linarith : r/2≤r)
  have agree := Measure.eqOn_open_of_ae_eq (heq.trans (ae_restrict_of_ae_restrict_of_subset sub hcut))
    isOpen_ball hrep (hqreg.continuousOn.mono sub)
  intro x hx hx0 y hy hy0
  have hy' := agree hy
  have hx' := agree hx
  simp only [q,σ,signedExtension_of_nonneg 0 _ _ hx0,signedExtension_of_nonneg 0 _ _ hy0] at hx' hy'
  simpa only [←hy',←hx'] using hmod x hx y hy

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.natural_growth_dirichlet_holder_of_c1


