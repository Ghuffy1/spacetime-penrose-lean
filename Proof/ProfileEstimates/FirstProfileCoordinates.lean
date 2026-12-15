module

public import ProfileEstimates.FirstProfileValue
public import JSPPenrose.CoordinateTruncationGeometry
public import JSPPenrose.InteriorEllipticChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Set Filter Matrix
open scoped Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The actual fields and their first derivatives and covariant Hessian in
a smooth chart of the initial data. -/
def chartFirstJet (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (y : SpatialPoint) : Input :=
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  (z y, (fun i => fderiv ℝ z y (spatialDirection i)),
    (fun i => fderiv ℝ f y (spatialDirection i)), coordinateHessian (c.metricInCoordinates data) f y)

/-- Classical first equation on the interior of a Dirichlet truncation,
in smooth coordinates with the given metric and scaled background tensor. -/
def SolvesFirstTrace (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (a scale τ : ℝ) (hs : 0 < scale) : Prop :=
  ∀ (c : SmoothCoordinateChart M) (y : SpatialPoint), y ∈ c.chart.target →
    c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M →
    ContDiffAt ℝ 2 (F ∘ c.chart.symm) y ∧
    traceValue ((c.metricInCoordinates data y)⁻¹) (a • c.tensorInCoordinates data y)
      scale hs (chartFirstJet c data F Z y) = τ * F (c.chart.symm y)

private theorem firstTraceCharts_of_factored_trace (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale) (T : M → ℝ) (factor : ℝ)
    (hT : ∀ p ∈ D, a*data.intrinsicTrace data.secondFundamentalForm p = factor*T p) (hfactor : |factor| ≤ 1)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (heq : SolvesFirstTrace D data F Z a scale τ hs) :
    HasFirstTraceCharts D F T scale τ hs := by
  intro p hp
  by_cases hreg : p ∈ interior D ∩ (𝓡∂ 3).interior M
  · let c := interiorSmoothCoordinateChart p
    have hsrc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hreg.2
    let x := c.chart p
    have ht : x ∈ c.chart.target := c.chart.map_source hsrc
    have hback : c.chart.symm x = p := c.chart.left_inv hsrc
    obtain ⟨hC2, htrace⟩ := heq c x ht (hback ▸ hreg)
    have hid := c.intrinsicTrace_eq_coordinates data data.secondFundamentalForm ht
    rw [hback, c.tensorComponents_secondFundamentalForm] at hid
    refine Or.inr ⟨hreg.1, c.chart, hsrc, c.metricInCoordinates data, a • c.tensorInCoordinates data x,
      chartFirstJet c data F Z x, factor, (c.metricInCoordinates_posDef data ht).inv, hC2,
      fun _ => rfl, rfl, htrace, ?_, hfactor⟩
    rw [← hT p hp,hid]
    simp only [tensorTrace, JSPPenrose.tensorTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Or.inl (hDir p hp hreg)

theorem firstTraceCharts_of_classical_solution (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale) (ha : |a| ≤ 1)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (heq : SolvesFirstTrace D data F Z a scale τ hs) :
    HasFirstTraceCharts D F (data.intrinsicTrace data.secondFundamentalForm) scale τ hs := by
  exact firstTraceCharts_of_factored_trace D data F Z a scale τ hs _ a (fun _ _ => rfl) ha hDir heq

/-- The capillary forcing is bounded by the actual homotopy factor times
the value bound on the trace, including when that factor is zero. -/
theorem classical_capillary_bound (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (a scale τ B : ℝ) (hs : 0 < scale) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hbound : ∀ p ∈ D, |data.intrinsicTrace data.secondFundamentalForm p| ≤ B)
    (hD : IsCompact D) (hF : ContinuousOn F D)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (heq : SolvesFirstTrace D data F Z a scale τ hs) (x : M) (hx : x ∈ D) :
    |τ*F x| ≤ |a| * B := by
  let T := fun p => a*data.intrinsicTrace data.secondFundamentalForm p
  have hcharts := firstTraceCharts_of_factored_trace D data F Z a scale τ hs T 1
    (fun _ _ => (one_mul _).symm) (by norm_num) hDir heq
  have h := first_profile_value_bound_of_trace_charts T (|a| * B) scale τ (mul_nonneg (abs_nonneg _) hB)
    hs hτ D hD F hF hcharts (fun p hp => by
      simpa only [T,abs_mul] using mul_le_mul_of_nonneg_left (hbound p hp) (abs_nonneg a)) x hx
  rw [abs_mul,abs_of_pos hτ,mul_comm]
  exact (le_div_iff₀ hτ).mp h

/-- A homogeneous classical first trace on a compact zero-Dirichlet
truncation forces the entire first field to vanish. -/
theorem classical_first_profile_eq_zero (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (scale τ : ℝ) (hs : 0 < scale) (hτ : 0 < τ) (hD : IsCompact D) (hF : ContinuousOn F D)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (heq : SolvesFirstTrace D data F Z 0 scale τ hs) : EqOn F 0 D := by
  have hcharts := firstTraceCharts_of_factored_trace D data F Z 0 scale τ hs (fun _ => 0) 1
    (by simp) (by norm_num) hDir heq
  intro x hx
  have h := first_profile_value_bound_of_trace_charts (fun _ : M => 0) 0 scale τ le_rfl hs hτ D hD F hF
    hcharts (by simp) x hx
  simpa using h

/-- Outer gradient and strict height for classical first profiles on the
canonical truncations. The radius is fixed before the homotopy coefficient
and the two fields. The tensor-free exterior and common value bound follow
from compact support, the manifold geometry and the first equation. -/
theorem eventually_classical_truncation_outer_height [T2Space M] [ConnectedSpace M]
    (e : AsymptoticEnd M) (data : SmoothInitialData M) (hdecay : e.HasRequiredDecay data)
    (hcore : e.compactSet.Nonempty) (S : Set M) (hS : IsCompact S)
    (hK : ∀ p ∉ S, data.secondFundamentalForm p = 0) :
    ∃ C ≥ (0 : ℝ), ∀ (scale epsilon τ : ℝ) (hs : 0 < scale), 0 < epsilon → 0 < τ →
    ∀ᶠ R : ℝ in atTop, let D := (e.outerTail R)ᶜ
      ∀ (F Z : M → ℝ) (a : ℝ), |a| ≤ 1 → ContinuousOn F D →
      (∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0) →
      SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (x : SpatialPoint) (L : SpatialPoint →L[ℝ] ℝ), ‖x‖ = R →
      HasFDerivWithinAt (F ∘ e.chart.symm) L (outerShell R) x → Z (e.chart.symm x) = 0 →
      let j : Input := (Z (e.chart.symm x), 0, fun i => L (spatialDirection i), 0)
      let g := (e.metricInCoordinates data x)⁻¹
      Real.sqrt (slopeNormSq g j) ≤ 20 * (C / τ) / R ∧
        -epsilon / 2 < height g scale hs j ∧ height g scale hs j ≤ 0 := by
  obtain ⟨C, hC, houter⟩ := eventually_outer_height_of_compactly_supported_tensor e data hdecay S hS hK
  obtain ⟨r, hr, haway⟩ := e.exists_radius_avoiding_compact data hdecay hS
  refine ⟨C, hC, ?_⟩
  intro scale epsilon τ hs he hτ
  filter_upwards [houter scale epsilon τ hs he hτ, eventually_gt_atTop (2 * max e.radius r)] with R hprev hlarge
  intro D F Z a ha hcont hDir heq x L hx hL hZ j g
  have hr₁ : e.radius < R / 2 := by linarith only [hlarge, le_max_left e.radius r]
  have hr₂ : r < R / 2 := by linarith only [hlarge, le_max_right e.radius r]
  have hR : 0 < R := by linarith only [hr₂, hr]
  have hR' : e.radius ≤ R := by linarith only [hr₁, hR]
  have htarget (y : SpatialPoint) (hy : R / 2 ≤ ‖y‖) : y ∈ e.chart.target := by
    rw [e.chart_target]
    exact hr₁.trans_le hy
  have hdom (y : SpatialPoint) (hy : y ∈ outerShell R) : e.chart.symm y ∈ D := by
    have ht := htarget y hy.1
    apply (e.mem_compl_outerTail_iff_norm_le hR' (e.chart.map_target ht)).2
    simpa only [e.chart.right_inv ht] using hy.2
  let J := fun y : SpatialPoint => if ‖y‖ = R then j else chartFirstJet e.toSmoothCoordinateChart data F Z y
  have hcharts := firstTraceCharts_of_classical_solution D data F Z a scale τ hs ha hDir heq
  have hbound := hprev D (e.isCompact_compl_outerTail data hdecay hcore hR') F hcont hcharts J hdom
  have hj : J x = j := ite_eq_left hx
  rw [← hj]
  apply hbound _ _ x L hx hL (by rw [hj]; intro i; rfl) (by rw [hj]; exact hZ)
  · intro y hy
    have hyS : y ∈ outerShell R := ⟨by rw [hy]; linarith only [hR], hy.le⟩
    have ht := htarget y hyS.1
    apply hDir _ (hdom y hyS)
    intro hreg
    have hlt := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt e hR hR' (e.chart.map_target ht)).1 hreg.1
    rw [e.chart.right_inv ht, hy] at hlt
    exact (lt_irrefl R) hlt
  · intro y hi ho
    have ht := htarget y hi.le
    have hsrc := e.chart.map_target ht
    have hinside := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt e hR hR' hsrc).2
      (by simpa only [e.chart.right_inv ht] using ho)
    obtain ⟨hf, hsolve⟩ := heq e.toSmoothCoordinateChart y ht ⟨hinside, e.source_subset_interior hsrc⟩
    have hz : e.tensorInCoordinates data y = 0 := by
      ext i k
      change data.secondFundamentalForm (e.chart.symm y) _ _ = 0
      rw [hK _ (haway _ (hr₂.trans hi))]
      rfl
    change traceValue _ (a • e.tensorInCoordinates data y) _ _ _ = _ at hsolve
    rw [hz, smul_zero] at hsolve
    simp only [J, ite_eq_right ho.ne]
    exact ⟨hf, rfl, hsolve⟩

end JSPPenrose.FixedProfileJet

