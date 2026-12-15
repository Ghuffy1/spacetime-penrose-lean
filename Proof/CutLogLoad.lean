import CutClassicalLoad
import FirstLogCollar

/-! The actual logarithmic field has an L² right-hand side on the
physical cut, with both viscosity and the zeroth-order term included. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter MeasureTheory Manifold ManifoldMixedGraph IntrinsicH1
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance logLoadMeas : MeasurableSpace M := borel M
local instance logLoadBorel : BorelSpace M := ⟨rfl⟩

theorem cut_logarithmic_weak_load [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hint : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (D : Set M) (hk : IsCompact D)
    (unique : UniqueMDiffOn (𝓡∂ 3) D) (hc : IsCompact (closure (interior D)))
    (d Z z : M → ℝ) (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (posD : ∀ x ∈ D, 0 ≤ d x)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (hz : Continuous z) (ext : EqOn z Z D)
    (n a k ν τ : ℝ) (hn : 0<n) (ha : 0<a) (hK : 0<k) (W : IntrinsicH1 data (interior D) hc) :
    let g := fun x => Real.log (1+a*d x)/k
    let V := fun x => data.profileFlux n hn Z g x + ν • data.gradient g x
    let J := valueMap data hc
    ((J W : M → ℝ) =ᵐ[data.volume] (interior D).indicator g) →
    (∀ w : EnergyGenerator data (interior D) hc,
      let t := (EnergyGenerator.toSmooth data hc w : M → ℝ)
      profileFluxFunctional data hc n hn z hz W w =
        ∫ x, data.metric.inner x (data.profileFlux n hn z g x) (data.gradient t x) ∂data.volume ∧
      dirichletForm data hc W w = ∫ x, scalarGradientPairingDensity data g t x ∂data.volume) →
    ∃ f : Lp ℝ 2 data.volume,
      (∀ᵐ x ∂data.volume, x ∈ interior D → f x = τ*g x - data.vectorDivergence V x) ∧
      ∀ w : EnergyGenerator data (interior D) hc,
        profileFluxFunctional data hc n hn z hz W w + ν*dirichletForm data hc W w +
          τ*inner ℝ (J W) (J w) = inner ℝ f (J w) := by
  intro g V J values parts
  let slope := fun x => a/(k*(1+a*d x))
  let weight := data.profileWeight n hn Z g
  let A := fun x => (weight x+ν)*slope x
  have arg (x : M) (hx : x ∈ D) : 0 < 1+a*d x := by have := posD x hx; positivity
  have regG (x : M) (hx : x ∈ D) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g x := by
    have scalar : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (1+a*y)/k) (d x) :=
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).log (arg x hx).ne').div_const k
    exact scalar.contMDiffAt.comp x (hd x)
  have regS (x : M) (hx : x ∈ D) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ slope x := by
    have scalar : ContDiffAt ℝ ∞ (fun y : ℝ => a/(k*(1+a*y))) (d x) :=
      contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
        (mul_ne_zero hK.ne' (arg x hx).ne')
    exact scalar.contMDiffAt.comp x (hd x)
  have regW := data.cut_profile_weight_C1 Z g hZ regG n hn
  have regA : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 A D :=
    (regW.add contMDiffOn_const).mul fun x hx => ((regS x hx).of_le (by simp)).contMDiffWithinAt
  have grad (x : M) (hx : x ∈ D) : data.gradient g x = slope x • data.gradient d x := by
    have raw := ((((hasDerivAt_id (d x)).const_mul a).const_add 1).log (arg x hx).ne').div_const k
    simp only [id_eq,mul_one] at raw
    rw [show g = (fun y : ℝ => Real.log (1+a*y)/k) ∘ d from rfl,
      data.gradient_scalar_composition d _ ((hd x).mdifferentiableAt (by simp)) raw.differentiableAt,raw.deriv]
    congr 1
    dsimp only [slope]
    field_simp
    <;> ring
  have field (x : M) (hx : x ∈ D) : V x = (A • data.gradient d) x := by
    change weight x • data.gradient g x + ν • data.gradient g x = A x • data.gradient d x
    rw [←add_smul,grad x hx,smul_smul]
  have div (x : M) (hx : x ∈ interior D) : data.vectorDivergence V x = data.vectorDivergence (A • data.gradient d) x := by
    have germ : V =ᶠ[𝓝 x] A • data.gradient d := eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx) (fun y hy => field y hy)
    have hA := ((regA x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt one_ne_zero
    have rep := hA.smul_section ((data.gradient_smooth (hd x)).mdifferentiableAt (by simp))
    have congr := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (rep.congr_of_eventuallyEq (germ.mono fun y eq => congrArg (fun v => TotalSpace.mk' SpatialPoint y v) eq))
      rep (by simp) germ
    unfold SmoothInitialData.vectorDivergence
    rw [congr]
  have cg : ContinuousOn g D := fun x hx => (regG x hx).continuousAt.continuousWithinAt
  obtain ⟨f,load,balance⟩ := cut_classical_gradient_load data hint D hk unique d A (fun y => τ*g y)
    hd regA (continuousOn_const.mul cg)
  refine ⟨f,load.mono (fun x h hx => (h hx).trans (by rw [div x hx])),?_⟩
  intro w
  let t := (EnergyGenerator.toSmooth data hc w : M → ℝ)
  have ht := (EnergyGenerator.toSmooth data hc w).property.1
  have compact := generator_compact_support hc (EnergyGenerator.toSmooth data hc w)
  have sub : tsupport t ⊆ interior D := (EnergyGenerator.toSmooth data hc w).property.2
  let j (x : M) := mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x)
  have cj : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 0 j := fun x => (ht x).mvfderiv
    ((data.gradient_smooth (hd x)).of_le (by simp)) (by simp)
  have off (x : M) (hx : x ∉ tsupport t) : data.gradient t x = 0 ∧ j x = 0 := by
    have germ : t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    constructor
    · rw [data.gradient_eq_of_eventuallyEq germ]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero,map_zero]
    · simp only [j,mvfderiv_eq_of_eventuallyEq germ,mvfderiv_zero,zero_apply]
  have pair (x : M) : data.metric.inner x (data.gradient d x) (data.gradient t x) = j x :=
    (data.metric.symm x _ _).trans (data.gradient_pairing t x _)
  let P := fun x => weight x*slope x*j x
  let Q := fun x => slope x*j x
  let T := fun x => g x*t x
  have int (v : M → ℝ) (cv : ContinuousOn v D) (outside : ∀ x ∉ tsupport t, v x = 0) : Integrable v data.volume := by
    let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    have same : v = D.indicator v := funext fun x => by
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,outside x (fun h => hx (interior_subset (sub h)))]
    rw [same]
    exact (integrable_indicator_iff hk.isClosed.measurableSet).mpr (cv.integrableOn_compact hk)
  have cs : ContinuousOn slope D := fun x hx => (regS x hx).continuousAt.continuousWithinAt
  have ip : Integrable P data.volume := int P ((regW.continuousOn.mul cs).mul cj.continuous.continuousOn)
    (fun x hx => by simp only [P,(off x hx).2,mul_zero])
  have iq : Integrable Q data.volume := int Q (cs.mul cj.continuous.continuousOn)
    (fun x hx => by simp only [Q,(off x hx).2,mul_zero])
  have it : Integrable T data.volume := int T (cg.mul ht.continuous.continuousOn)
    (fun x hx => by simp only [T,image_eq_zero_of_notMem_tsupport hx,mul_zero])
  have valW : (J w : M → ℝ) =ᵐ[data.volume] t := by
    change (valueMap data hc (w : IntrinsicH1 data (interior D) hc) : M → ℝ) =ᵐ[data.volume] t
    rw [valueMap_coe]
    exact EnergyGenerator.valueLp_ae data hc w
  have principal : profileFluxFunctional data hc n hn z hz W w = ∫ x, P x ∂data.volume := by
    rw [(parts w).1]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change data.metric.inner x (data.profileFlux n hn z g x) (data.gradient t x) = P x
    by_cases hx : x ∈ tsupport t
    · have mem := interior_subset (sub hx)
      have wEq : data.profileWeight n hn z g x = weight x := by
        simp only [weight,SmoothInitialData.profileWeight,SmoothInitialData.profileHeight,ext mem]
      simp only [P,SmoothInitialData.profileFlux,wEq,grad x mem, map_smul,smul_apply,smul_eq_mul,pair]
      ring
    · rw [(off x hx).1,map_zero]
      simp only [P,(off x hx).2,mul_zero]
  have viscous : dirichletForm data hc W w = ∫ x, Q x ∂data.volume := by
    rw [(parts w).2]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change data.metric.inner x (data.gradient g x) (data.gradient t x) = Q x
    by_cases hx : x ∈ tsupport t
    · simp only [Q,grad x (interior_subset (sub hx)),map_smul,smul_apply,smul_eq_mul,pair]
    · rw [(off x hx).1,map_zero]
      simp only [Q,(off x hx).2,mul_zero]
  have reaction : inner ℝ (J W) (J w) = ∫ x, T x ∂data.volume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [values,valW] with x h h'
    change inner ℝ (J W x) (J w x) = g x * t x
    rw [Real.inner_apply,h,h']
    by_cases hx : x ∈ interior D
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h)),mul_zero,mul_zero]
  have out : inner ℝ f (J w) = ∫ x, f x*t x ∂data.volume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [valW] with x h
    change inner ℝ (f x) (J w x) = f x*t x
    rw [Real.inner_apply,h]
  have isum : Integrable (fun x => P x + ν * Q x) data.volume := ip.add (iq.const_mul ν)
  rw [principal,viscous,reaction,out,←balance t (ht.of_le (by simp)) compact sub,
    ←integral_const_mul,←integral_const_mul,←integral_add ip (iq.const_mul ν),
    ←integral_add isum (it.const_mul τ)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [P,Q,T,j,A,Pi.add_apply]
  ring

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.cut_logarithmic_weak_load
