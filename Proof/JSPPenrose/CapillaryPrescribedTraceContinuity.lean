import JSPPenrose.CapillaryTraceCoordinates
import JSPPenrose.FiniteHessianContinuity

/-! Uniform dependence of the intrinsic first-equation trace on the prescribed
value on compact subsets where the reference scalar has two derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace JSPPenrose.CapillaryTrace
open Bundle Filter Manifold Set CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem trace_continuousAt_prescribed_value (data : SmoothInitialData M)
    (F : M → ℝ) (n : ℝ) (hn : 0 < n) (p : M) (v : ℝ)
    (reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p) :
    ContinuousAt (fun y : M × ℝ => traceValue data (fun _ => y.2) F n hn y.1) (p,v) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have grad := data.gradient_contMDiffAt_one reg
  have sq : ContinuousAt (slopeNormSq data F) p := (grad.inner_bundle grad).continuousAt
  let S := fun y : M × ℝ => slopeNormSq data F y.1
  let H := fun y : M × ℝ => height data (fun _ => y.2) F n hn y.1
  let W := fun y : M × ℝ => fluxWeight data (fun _ => y.2) F n hn y.1
  have lift (f : M → ℝ) (hf : ContinuousAt f p) : ContinuousAt (fun y : M × ℝ => f y.1) (p,v) :=
    hf.comp' (f := Prod.fst) (x := (p,v)) continuousAt_fst
  have hs : ContinuousAt S (p,v) := lift _ sq
  have hh : ContinuousAt H (p,v) :=
    (profileHeight_contDiff (V := ℝ) n hn).continuous.continuousAt.comp
      (continuousAt_snd.prodMk hs.sqrt)
  have lapse := (profileLapse_contDiff n).continuous.continuousAt.comp hh
  have slope := (profileSlope_contDiff n).continuous.continuousAt.comp hh
  have nonneg : 0 ≤ S (p,v) := by
    change 0 ≤ data.metric.inner p (data.gradient F p) (data.gradient F p)
    rw [← data.tangentNorm_sq]
    positivity
  have denom : ContinuousAt (fun y => 1 + (profileLapse n (H y)) ^ 2 * S y) (p,v) :=
    continuousAt_const.add ((lapse.pow 2).mul hs)
  have denpos : 0 < 1 + (profileLapse n (H (p,v))) ^ 2 * S (p,v) := by positivity
  have hw : ContinuousAt W (p,v) := lapse.div denom.sqrt (Real.sqrt_pos.mpr denpos).ne'
  have response : ContinuousAt (fun y => normSquareResponse (profileLapse n) (H y) (S y)) (p,v) := by
    simpa only [normSquareResponse, logarithmicSlope_profileLapse, Pi.add_def, Pi.sub_def,
      Pi.mul_def, Pi.inv_def, Function.comp_def] using
      continuousAt_const.add (slope.mul (continuousAt_const.sub (denom.inv₀ denpos.ne')))
  have positive := normSquareResponse_pos (profileLapse n) (profileLapse_pos n)
    (profileLapse_monotone hn.le) (H (p,v)) (S (p,v)) nonneg
  have corr : ContinuousAt (fun y : M × ℝ => correction data (fun _ => y.2) F n hn y.1) (p,v) :=
    ((slope.add continuousAt_const).div response positive.ne').mul (hw.pow 2)
  have tensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun x => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        x (data.secondFundamentalForm x)) p :=
    (data.tensor_smooth.contMDiffAt (x := p)).of_le (by simp)
  have pair : ContinuousAt (fun x => data.secondFundamentalForm x (data.gradient F x) (data.gradient F x)) p :=
    (contMDiffAt_totalSpace_iff.mp
      (ContMDiffAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint) tensor grad grad)).2.continuousAt
  have trace := (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := p))).continuousAt
  have lap := data.laplacian_continuousAt_two reg
  have hess := data.hessianTensor_pairing_continuousAt_two_of_one_fields reg grad grad
  exact ((lift _ trace).add (hw.mul (lift _ lap))).sub
    (corr.mul ((lift _ pair).add (hw.mul (lift _ hess))))

theorem compact_trace_prescribed_value_modulus (data : SmoothInitialData M)
    (K : Set M) (compact : IsCompact K) (F Z : M → ℝ) (n : ℝ) (hn : 0 < n)
    (reg : ∀ p ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p) (cont : ∀ p ∈ K, ContinuousAt Z p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ p ∈ K, ∀ Z' : M → ℝ, |Z' p - Z p| < δ →
      |traceValue data Z' F n hn p - traceValue data Z F n hn p| < ε := by
  let trace := fun y : M × ℝ => traceValue data (fun _ => y.2) F n hn y.1
  let shift := fun y : M × ℝ => (y.1, Z y.1 + y.2)
  let base := fun y : M × ℝ => (y.1, Z y.1)
  let good := {y : M × ℝ | |trace (shift y) - trace (base y)| < ε}
  have tube : good ∈ (𝓝ˢ K) ×ˢ (𝓝 (0 : ℝ)) := by
    apply compact.mem_nhdsSet_prod_of_forall
    intro p hp
    rw [← nhds_prod_eq]
    have hz : ContinuousAt (fun y : M × ℝ => Z y.1) (p,0) := (cont p hp).comp continuousAt_fst
    have ht : ContinuousAt trace (p,Z p) := trace_continuousAt_prescribed_value data F n hn p _ (reg p hp)
    have atShift : ContinuousAt trace (shift (p,0)) := by simpa only [shift,add_zero] using ht
    have perturbed : ContinuousAt (fun y => trace (shift y)) (p,0) :=
      atShift.comp (continuousAt_fst.prodMk (hz.add continuousAt_snd))
    have initial : ContinuousAt (fun y => trace (base y)) (p,0) :=
      ht.comp' (f := base) (x := (p,0)) (continuousAt_fst.prodMk hz)
    exact (perturbed.sub initial).abs (isOpen_Iio.mem_nhds
      (by
        change |trace (p,Z p + 0) - trace (p,Z p)| < ε
        simpa only [add_zero,sub_self,abs_zero] using hε))
  obtain ⟨U,hU,V,hV,rectangle⟩ := Filter.mem_prod_iff.mp tube
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ,hδ,?_⟩
  intro p hp Z' close
  have hv : Z' p - Z p ∈ V := ball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using close)
  have ok := rectangle (show (p,Z' p - Z p) ∈ U ×ˢ V from ⟨subset_of_mem_nhdsSet hU hp,hv⟩)
  change |traceValue data (fun _ => Z p + (Z' p - Z p)) F n hn p -
    traceValue data (fun _ => Z p) F n hn p| < ε at ok
  rw [show Z p + (Z' p - Z p) = Z' p by ring] at ok
  exact ok

end JSPPenrose.CapillaryTrace
