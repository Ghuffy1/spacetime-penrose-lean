import FirstLogWeakBound

/-! The two-point argument on a coordinate region needs an oscillation bound
and a modulus when one point is on the Dirichlet boundary. Both follow for
weak viscous solutions from the one-point estimate on the physical cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Metric Filter MeasureTheory Manifold OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance pairMeas : MeasurableSpace M := borel M
local instance pairBorel : BorelSpace M := ⟨rfl⟩

private theorem linear_le_log_cost {P r D B : ℝ} (hP : 0 ≤ P) (hr : 0 ≤ r) (hrD : r ≤ D)
    (hB : 0 < B) (cost : P * Real.exp (P * D) ≤ B) : P * r ≤ Real.log (1 + B * r) := by
  let t := P*r
  have ht : 0 ≤ t := mul_nonneg hP hr
  have e := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at e
  have e' : -t+1 ≤ 1 / Real.exp t := by simpa only [one_div] using e
  have lower := (le_div_iff₀ (Real.exp_pos t)).mp e'
  have upper : Real.exp t ≤ 1+t*Real.exp t := by linarith only [lower]
  have expBound : Real.exp t ≤ Real.exp (P*D) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrD hP)
  have scaleBound := mul_le_mul_of_nonneg_right cost hr
  have logArg : 0 < 1+B*r := by positivity
  apply (Real.le_log_iff_exp_le logArg).mpr
  calc
    Real.exp t ≤ 1+t*Real.exp t := upper
    _ ≤ 1+t*Real.exp (P*D) := add_le_add_right (mul_le_mul_of_nonneg_left expBound ht) _
    _ ≤ 1+B*r := by dsimp only [t]; nlinarith only [scaleBound]

omit [T2Space M] in
/-- The same threshold works for every field dominated by the defining
function. Either endpoint can be on the physical boundary. -/
theorem cut_chart_log_contact (D : Set M) (d : M → ℝ) (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d)
    (edge : ∀ x ∈ frontier D, d x = 0) (A : ℝ) (hA : 0 ≤ A)
    (c : SmoothCoordinateChart M) (K : Set SpatialPoint) (compact : IsCompact K)
    (convex : Convex ℝ K) (target : K ⊆ c.chart.target) (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ B₀ > (0:ℝ), ∀ B ≥ B₀, 1 ≤ B*δ ∧ ∀ U : M → ℝ, (∀ p, |U p| ≤ A*|d p|) →
      (∀ x ∈ K, ∀ y ∈ K, |U (c.chart.symm x)-U (c.chart.symm y)| ≤ Real.log (1+B*δ)/k) ∧
      ∀ x ∈ K, ∀ y ∈ K, c.chart.symm x ∈ frontier D ∨ c.chart.symm y ∈ frontier D →
        |U (c.chart.symm x)-U (c.chart.symm y)| ≤ Real.log (1+B*dist x y)/k := by
  let f := d ∘ c.chart.symm
  have smooth (x) (hx : x ∈ K) : ContDiffAt ℝ 1 f x :=
    c.scalar_contDiffAt_of_contMDiffAt_one d (target hx) (hd.of_le (by simp)).contMDiffAt
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ f) K from fun x hx => ((smooth x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨H,hH⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun x hx => (smooth x hx).continuousAt.continuousWithinAt)
  let L := A*max 0 C
  let P := k*L
  let V := A*max 0 H
  have hL : 0 ≤ L := mul_nonneg hA (le_max_left _ _)
  have hP : 0 ≤ P := mul_nonneg hk.le hL
  let B₀ := max 1 (max (1/δ) (max ((Real.exp (2*V*k)-1)/δ) (P*Real.exp (P*diam K))))
  have den : 1/δ ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have osc : (Real.exp (2*V*k)-1)/δ ≤ B₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have slope : P*Real.exp (P*diam K) ≤ B₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B₀,hB₀,?_⟩
  intro B lower
  have hB := hB₀.trans_le lower
  refine ⟨(div_le_iff₀ hδ).mp (den.trans lower),?_⟩
  intro U control
  have value (x) (hx : x ∈ K) : |U (c.chart.symm x)| ≤ V :=
    (control _).trans (mul_le_mul_of_nonneg_left ((hH x hx).trans (le_max_right _ _)) hA)
  have distance (x y) (hx : x ∈ K) (hy : y ∈ K) :
      |f x - f y| ≤ max 0 C * dist x y := by
    simpa only [Real.norm_eq_abs,dist_eq_norm] using
      convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (smooth z hz).differentiableAt one_ne_zero)
        (fun z hz => (hC z hz).trans (le_max_right _ _)) hy hx
  have fromEdge (x y) (hx : x ∈ K) (hy : y ∈ K) (ex : c.chart.symm x ∈ frontier D) :
      |U (c.chart.symm x)-U (c.chart.symm y)| ≤ L * dist x y := by
    have fx : f x = 0 := edge _ ex
    have ux : U (c.chart.symm x) = 0 := abs_nonpos_iff.mp
      (by simpa only [edge _ ex,abs_zero,mul_zero] using control (c.chart.symm x))
    have fd := distance x y hx hy
    rw [fx,zero_sub,abs_neg] at fd
    rw [ux,zero_sub,abs_neg]
    exact (control _).trans (by simpa only [L,f,Function.comp_apply,mul_assoc] using mul_le_mul_of_nonneg_left fd hA)
  constructor
  · intro x hx y hy
    have size : |U (c.chart.symm x)-U (c.chart.symm y)| ≤ 2*V :=
      (abs_sub _ _).trans (by linarith only [value x hx,value y hy])
    apply size.trans
    apply (le_div_iff₀ hk).mpr
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 1+B*δ)).mpr
    linarith only [(div_le_iff₀ hδ).mp (osc.trans lower)]
  · intro x hx y hy physical
    have small : |U (c.chart.symm x)-U (c.chart.symm y)| ≤ L*dist x y := by
      rcases physical with ex | ey
      · exact fromEdge x y hx hy ex
      · simpa only [abs_sub_comm (U (c.chart.symm y)),dist_comm y x] using fromEdge y x hy hx ey
    apply small.trans
    apply (le_div_iff₀ hk).mpr
    simpa only [P,mul_assoc,mul_comm k,mul_left_comm] using
      linear_le_log_cost hP dist_nonneg (dist_le_diam_of_mem compact.isBounded hx hy) hB (slope.trans lower)

/-- A common threshold for all positive viscosities and all weak solutions,
for contacts with either of the actual two boundary spheres. -/
theorem prepared_first_weak_chart_contact (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∀ (e : SmoothCoordinateChart M) (K : Set SpatialPoint), IsCompact K → Convex ℝ K → K ⊆ e.chart.target →
    ∀ k δ : ℝ, 0 < k → 0 < δ → ∃ B₀ > (0:ℝ),
      let controls (U : M → ℝ) := ∀ B ≥ B₀, 1 ≤ B*δ ∧
        (∀ x ∈ K, ∀ y ∈ K, |U (e.chart.symm x)-U (e.chart.symm y)| ≤ Real.log (1+B*δ)/k) ∧
        ∀ x ∈ K, ∀ y ∈ K, e.chart.symm x ∈ frontier D ∨ e.chart.symm y ∈ frontier D →
          |U (e.chart.symm x)-U (e.chart.symm y)| ≤ Real.log (1+B*dist x y)/k
      ∀ ν > (0:ℝ), ∀ u : IntrinsicH1 data (interior D) hc,
      ∀ z : C(M,ℝ), EqOn z Z D → (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v +
          ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ u) (valueMap data hc v)) →
      (∃ U : M → ℝ, U =ᵐ[data.volume] (valueMap data hc u : M → ℝ) ∧ (∀ x ∉ interior D, U x = 0) ∧ controls U) ∧
      ∀ F : M → ℝ, ContinuousOn F D → (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) →
        (∀ x ∈ frontier D, F x = 0) ∧ controls (D.indicator F) := by
  classical
  intro D
  obtain ⟨hc,unique,inside,d,hd,_,edge,estimate⟩ := prepared_first_weak_boundary_estimate
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  have compactD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense := two_end_closure_interior c b geometry.disjoint R T hR hT core
  let : data.volume.IsOpenPosMeasure := data.volume_isOpenPosMeasure
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ hn hτ e K compact convex target k δ hk hδ
  obtain ⟨a,ha,j,hj,atBoundary⟩ := estimate Z hZ n τ hn hτ
  let A := a/j
  obtain ⟨B₀,positive,contacts⟩ := cut_chart_log_contact D d hd (fun x hx => (edge x).mp hx)
    A (div_nonneg ha.le hj.le) e K compact convex target k δ hk hδ
  refine ⟨B₀,positive,?_⟩
  intro controls ν hν u z hz eq
  let v : M → ℝ := valueMap data hc u
  let U (x : M) := if x ∈ interior D ∧ |v x| ≤ A*|d x| then v x else 0
  have bound (x) : |U x| ≤ A*|d x| := by
    dsimp only [U]
    split_ifs with H
    · exact H.2
    · simpa only [abs_zero] using mul_nonneg (div_nonneg ha.le hj.le) (abs_nonneg (d x))
  refine ⟨⟨U,?_,fun x hx => ite_eq_right (fun H => hx H.1),?_⟩,?_⟩
  · filter_upwards [atBoundary ν hν u z hz eq,valueMap_zero_off_open_domain data isOpen_interior hc u] with x grow off
    by_cases hx : x ∈ interior D
    · exact ite_eq_left ⟨hx,(grow hx).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg ha.le hj.le))⟩
    · exact (ite_eq_right (fun H => hx H.1)).trans (off hx).symm
  · intro B hB
    exact ⟨(contacts B hB).1,(contacts B hB).2 U bound⟩
  · intro F hF rep
    let q := fun x => A*|d x|
    have hq : ContinuousOn q D := continuousOn_const.mul hd.continuous.abs.continuousOn
    have hmin : ContinuousOn (fun x => min |F x| (q x)) D :=
      continuous_min.comp_continuousOn (hF.abs.prodMk hq)
    have ae : (fun x => min |F x| (q x)) =ᵐ[data.volume.restrict (interior D)] (fun x => |F x|) := by
      filter_upwards [rep,ae_restrict_of_ae (atBoundary ν hν u z hz eq),ae_restrict_mem isOpen_interior.measurableSet] with x hx hg hi
      exact min_eq_left (hx ▸ (hg hi).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg ha.le hj.le)))
    have onOpen := Measure.eqOn_open_of_ae_eq ae isOpen_interior (hmin.mono interior_subset) (hF.abs.mono interior_subset)
    have onClosed := onOpen.of_subset_closure hmin hF.abs interior_subset (show D ⊆ closure (interior D) by rw [dense])
    have onD (x) (hx : x ∈ D) : |F x| ≤ q x := min_eq_left_iff.mp (onClosed hx)
    refine ⟨fun x hx => abs_nonpos_iff.mp ?_,?_⟩
    · simpa only [q,(edge x).mp hx,abs_zero,mul_zero] using onD x (compactD.isClosed.frontier_subset hx)
    · intro B hB
      refine ⟨(contacts B hB).1,(contacts B hB).2 (D.indicator F) ?_⟩
      intro x
      by_cases hx : x ∈ D
      · simpa only [indicator_of_mem hx] using onD x hx
      · simpa only [indicator_of_notMem hx,abs_zero] using mul_nonneg (div_nonneg ha.le hj.le) (abs_nonneg (d x))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.cut_chart_log_contact
#print axioms JSPPenrose.FixedProfileJet.prepared_first_weak_chart_contact
