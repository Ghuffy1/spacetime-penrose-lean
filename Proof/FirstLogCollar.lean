import FirstLogDivergence
import JSPPenrose.LevelSetRiccati

/-! A viscosity-independent logarithmic supersolution on both physical
Dirichlet collars for a second field that is only C¹ on the closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Manifold MeasureTheory OuterAtlas CoupledWarp ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance collarMeas : MeasurableSpace M := borel M
local instance collarBorel : BorelSpace M := ⟨rfl⟩

private theorem log_amplitude (k e H : ℝ) (hk : 0 < k) (he : 0 < e) (hH : 0 ≤ H) :
    ∃ η ∈ Ioc (0:ℝ) e, ∃ a > (0:ℝ),
      (∀ x ∈ Icc (0:ℝ) η, 1 ≤ a/(k*(1+a*x))) ∧
      ∀ x ≥ η, H ≤ Real.log (1+a*x)/k := by
  let η := min e (1/(2*k))
  have heta : 0 < η := lt_min he (by positivity)
  let a := Real.exp (k*H)/η
  have ha : 0 < a := div_pos (Real.exp_pos _) heta
  have prod : a*η = Real.exp (k*H) := div_mul_cancel₀ _ heta.ne'
  have big : 1 ≤ a*η := prod.symm ▸ Real.one_le_exp_iff.mpr (mul_nonneg hk.le hH)
  have small : η*(2*k) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right e (1/(2*k)))
  refine ⟨η, ⟨heta,min_le_left _ _⟩,a,ha,?_,?_⟩
  · intro x hx
    apply (le_div_iff₀ (mul_pos hk (by have := hx.1; positivity))).mpr
    have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 ha.le) hk.le
    have lead := mul_le_mul_of_nonneg_left big hk.le
    have last := mul_le_mul_of_nonneg_left small ha.le
    nlinarith only [bound,lead,last]
  · intro x hx
    apply (le_div_iff₀ hk).mpr
    have bound := mul_le_mul_of_nonneg_left hx ha.le
    rw [prod] at bound
    have hlog := Real.log_le_log (Real.exp_pos (k*H)) (show Real.exp (k*H) ≤ 1+a*x by linarith)
    simpa only [Real.log_exp,mul_comm H k] using hlog

private theorem closed_cut_log_barrier (data : SmoothInitialData M) (D : Set M) (compact : IsCompact D)
    (unique : UniqueMDiffOn (𝓡∂ 3) D) (d : M → ℝ) (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d)
    (sign : ∀ x ∈ D, 0 ≤ d x) (regular : ∀ x ∈ D, d x = 0 → mvfderiv (I := 𝓡∂ 3) d x ≠ 0)
    (Z : M → ℝ) (hz : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n B H : ℝ)
    (hn : 4 ≤ n) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∃ k > (0:ℝ),
      let g := fun q => Real.log (1+a*d q)/k
      (∀ x ∈ D, η ≤ d x → H ≤ g x) ∧
      ∀ x ∈ interior D, d x ≤ η → ∀ ν : ℝ, 0 ≤ ν →
        data.vectorDivergence (fun q => data.profileFlux n (by linarith only [hn]) Z g q + ν • data.gradient g q) x ≤ -B := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let h := fun x => data.tangentNorm x (data.gradient d x)
  let N := data.unitGradient d
  have positive (x) (hx : x ∈ D) : 0 < d x+h x := by
    rcases eq_or_lt_of_le (sign x hx) with zero | pos
    · rw [←zero,zero_add]
      exact data.gradient_norm_pos (regular x hx zero.symm)
    · exact add_pos_of_pos_of_nonneg pos (data.tangentNorm_nonneg _ _)
  obtain ⟨low,hlow,all⟩ := compact.exists_forall_le'
    (hd.continuous.add (data.gradientNorm_continuous d hd)).continuousOn positive
  let l := low/2
  have hl : 0 < l := half_pos hlow
  let Q := D ∩ {x | d x ≤ l}
  have cQ : IsCompact Q := compact.inter_right (isClosed_le hd.continuous continuous_const)
  have floor (x) (hx : x ∈ Q) : l ≤ h x := by
    have bound : low ≤ d x+h x := all x hx.1
    have small : d x ≤ low/2 := hx.2
    dsimp only [l]
    linarith only [small,bound]
  have reg (x) (hx : x ∈ Q) : mvfderiv (I := 𝓡∂ 3) d x ≠ 0 := by
    intro zero
    have val := (data.gradient_eq_zero_iff d x).mpr zero
    have norm := (data.tangentNorm_eq_zero_iff _ _).mpr val
    exact (hl.trans_le (floor x hx)).ne' norm
  let geom := fun x => (data.laplacian d x-data.hessianTensor d x (N x) (N x))/h x
  have geo : ContinuousOn geom Q := by
    intro x hx
    have Nreg := data.unitGradient_smooth (hd x) (reg x hx)
    exact (((data.laplacian_smoothAt (hd x)).continuousAt.sub
      (data.hessianTensor_pairing_smooth (hd x) Nreg Nreg).continuousAt).div
      (data.gradientNorm_smoothAt (hd x) (reg x hx)).continuousAt (hl.trans_le (floor x hx)).ne').continuousWithinAt
  let dg := fun x => mvfderiv (I := 𝓡∂ 3) h x (N x)
  have regdg : ContinuousOn dg Q := by
    intro x hx
    exact (((data.gradientNorm_smoothAt (hd x) (reg x hx)).mvfderiv
      (data.unitGradient_smooth (hd x) (reg x hx)) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨P,bP⟩ := cQ.exists_bound_of_continuousOn geo
  obtain ⟨E,bE⟩ := cQ.exists_bound_of_continuousOn regdg
  obtain ⟨m,bm⟩ := compact.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨U,bU⟩ := compact.exists_bound_of_continuousOn (data.gradientWithin_norm_continuousOn unique hz)
  obtain ⟨k,hk,bar⟩ := logarithmic_normal_flux_upper n |m| l |P| |U| |E| B hn
    (abs_nonneg _) hl (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hB
  obtain ⟨η,he,a,ha,ds,high⟩ := log_amplitude k l H hk hl hH
  refine ⟨η,he.1,a,ha,k,hk,?_⟩
  intro g
  refine ⟨fun x _ large => high (d x) large,?_⟩
  intro x hx near ν hν
  have inside := interior_subset hx
  have collar : x ∈ Q := ⟨inside,near.trans he.2⟩
  have dz := ((hz x inside).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt (by norm_num)
  have arg : 0 < 1+a*d x := by have := sign x inside; positivity
  rw [physical_logarithmic_divergence data d Z hd n (by linarith) a k ν ha hk x arg (reg x collar) dz]
  apply bar (Z x) (h x) (a/(k*(1+a*d x))) (data.vectorDivergence N x)
    (mvfderiv (I := 𝓡∂ 3) Z x (N x)) (dg x) ν
  · exact (bm x inside).trans (le_abs_self _)
  · exact floor x collar
  · exact ds _ ⟨sign x inside,near⟩
  · rw [data.vectorDivergence_unitGradient (hd x) (reg x collar)]
    exact (bP x collar).trans (le_abs_self _)
  · rw [←data.gradient_pairing Z x (N x)]
    have norm : ‖N x‖ = 1 := by
      change ‖(h x)⁻¹ • data.gradient d x‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hl.trans_le (floor x collar)).le),
        ←data.tangentNorm_eq_bundle_norm x (data.gradient d x)]
      exact inv_mul_cancel₀ (hl.trans_le (floor x collar)).ne'
    have before := bU x inside
    rw [Real.norm_eq_abs,abs_of_nonneg (data.tangentNorm_nonneg _ _),
      data.gradientWithin_eq_gradient_of_uniqueMDiffAt (unique x inside) dz, data.tangentNorm_eq_bundle_norm] at before
    calc
      |inner ℝ (data.gradient Z x) (N x)| ≤ ‖data.gradient Z x‖*‖N x‖ := abs_real_inner_le_norm _ _
      _ = ‖data.gradient Z x‖ := by rw [norm,mul_one]
      _ ≤ |U| := before.trans (le_abs_self _)
  · exact (bE x collar).trans (le_abs_self _)
  · exact hν

theorem prepared_first_log_supersolution (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ d : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧ (∀ x, x ∈ frontier D ↔ d x = 0) ∧
      ∀ (Z : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D → ∀ (n B H : ℝ) (hn : 4 ≤ n), 0 ≤ B → 0 ≤ H →
        ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∃ k > (0:ℝ), let g := fun q => Real.log (1+a*d q)/k
        ∃ W : IntrinsicH1 data (interior D) hc,
          ((valueMap data hc W : M → ℝ) =ᵐ[data.volume] (interior D).indicator g) ∧
          (∀ x ∈ D, η ≤ d x → H ≤ g x) ∧
          (∀ x ∈ interior D, d x ≤ η → ∀ ν : ℝ, 0 ≤ ν →
            data.vectorDivergence (fun q => data.profileFlux n (by linarith only [hn]) Z g q + ν • data.gradient g q) x ≤ -B) ∧
          ∀ (z : M → ℝ) (hz : Continuous z) (w : EnergyGenerator data (interior D) hc),
            let t := (EnergyGenerator.toSmooth data hc w : M → ℝ)
            profileFluxFunctional data hc n (by linarith only [hn]) z hz W w =
              ∫ q, data.metric.inner q (data.profileFlux n (by linarith only [hn]) z g q) (data.gradient t q) ∂data.volume ∧
            dirichletForm data hc W w = ∫ q, scalarGradientPairingDensity data g t q ∂data.volume := by
  intro D
  obtain ⟨hc,d,hd,sign,edge,regular,functions⟩ :=
    prepared_first_log_flux seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  refine ⟨hc,d,hd,sign,edge,?_⟩
  intro Z hZ n B H hn hB hH
  obtain ⟨η,he,a,ha,k,hk,away,collar⟩ := closed_cut_log_barrier data D compact unique d hd
    (fun x hx => (sign x).mp hx) (fun x _ hz => regular x ((edge x).mpr hz)) Z hZ n B H hn hB hH
  obtain ⟨W,values,_,flux⟩ := functions a k ha hk
  exact ⟨η,he,a,ha,k,hk,W,values,away,collar,flux n (by linarith)⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.CoupledWarp.logarithmic_normal_flux_upper
#print axioms JSPPenrose.FixedProfileJet.physical_logarithmic_divergence
#print axioms JSPPenrose.FixedProfileJet.prepared_first_log_supersolution
