import JSPPenrose.AMOuterChartEquation
import JSPPenrose.AMOuterChartSlope
import JSPPenrose.AMOuterSlopeHessian

/-! Intrinsic Laplacian and double-axial Hessian estimates from the Euclidean graph bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}
open Curvature

variable {K C : ℝ}

theorem abs_sum₃ {v : I → ℝ} (h : ∀ i, |v i| ≤ C) : |∑ i, v i| ≤ 3 * C := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa [I] using he

structure ControlledAt (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) (C : ℝ) : Prop where
  lower : 1 ≤ C
  inv : ∀ i j : I, |(background c D).inv i j x| ≤ C
  conn : ∀ i j k : I, |(background c D).conn i j k x| ≤ C

theorem controlled (D : SmoothInitialData M) (hx : x ∈ c.chart.target) :
    ∃ C, ∀ᶠ y in 𝓝 x, ControlledAt D c y C := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun ij : I × I => |(background c D).inv ij.1 ij.2 x|)).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ijk : I × I × I =>
    |(background c D).conn ijk.1 ijk.2.1 ijk.2.2 x|)).bddAbove
  let C := 1 + |A| + |B|
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [abs_nonneg A,abs_nonneg B]
  have h1 (i j : I) : ∀ᶠ y in 𝓝 x, |(background c D).inv i j y| ≤ C := by
    have h : |(background c D).inv i j x| < C := lt_of_le_of_lt (hA ⟨(i,j),rfl⟩) (by
      dsimp only [C]; linarith only [le_abs_self A,abs_nonneg B])
    filter_upwards [(inv_germ D hx i j).smooth.continuousAt.abs.eventually (gt_mem_nhds h)]
      with y hy using le_of_lt hy
  have h2 (i j k : I) : ∀ᶠ y in 𝓝 x, |(background c D).conn i j k y| ≤ C := by
    have h : |(background c D).conn i j k x| < C := lt_of_le_of_lt (hB ⟨(i,j,k),rfl⟩) (by
      dsimp only [C]; linarith only [le_abs_self B,abs_nonneg A])
    filter_upwards [(conn_germ D hx i j k).smooth.continuousAt.abs.eventually (gt_mem_nhds h)]
      with y hy using le_of_lt hy
  refine ⟨C,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h1 i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (h2 i j)]
    with y hy hy' using ⟨hC,hy,hy'⟩

structure DerivBound (D : SmoothInitialData M) (u : M → ℝ) (p : M) (K : ℝ) : Prop where
  lap : |D.laplacian u p| ≤ K * D.jangWeight u p ^ 2
  axial : |Gradient.axial D u p| ≤ K * D.jangWeight u p ^ 4

theorem euclidWeight (hx : x ∈ c.chart.target)
    (hd : ∀ i : SpatialIndex, c.metricInCoordinates D x i i ≤ 2)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    Wsq eye (grad (u ∘ c.chart.symm) x) ≤ (3 * D.jangWeight u (c.chart.symm x)) ^ 2 := by
  have h := coordinate_slope hx hd hu (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_div,cosine,inv_inv,one_mul] at h
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (add_nonneg zero_le_one (d₁_nonneg _))] at he
  rw [Wsq_eye]
  exact he

def derivativeCost (C K : ℝ) : ℝ :=
  9 * C * (9 * K + 9 * C) + 9 * (9 * K + 9 * C) * (9 * C) ^ 2

theorem controlled_deriv (hx : x ∈ c.chart.target)
    (hd : ∀ i : SpatialIndex, c.metricInCoordinates D x i i ≤ 2)
    (hc : ControlledAt D c x C) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hk : 0 ≤ K) (hs : size (u ∘ c.chart.symm) x ≤ K ^ 2) :
    DerivBound D u (c.chart.symm x) (derivativeCost C K) := by
  let W := D.jangWeight u (c.chart.symm x)
  let f := u ∘ c.chart.symm
  let b := background c D
  let p := grad f x
  let H := components c (D.hessianTensor u) x
  have hw : 1 ≤ W := Gradient.weight_one D u _
  have hw' : 0 < W := D.jangWeight_pos _ _
  have hC := one_pos.trans_le hc.lower
  have hE : Wsq eye p ≤ (3 * W) ^ 2 := euclidWeight hx hd hu
  have hp (i : I) : |p i| ≤ 3 * W := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    rw [Wsq_eye] at hE
    linarith only [d₁_entry p i, hE]
  have hm (i : I) : |mv (invAt b x) p i| ≤ 9 * C * W := by
    have h (j : I) : |b.inv i j x * p j| ≤ C * (3 * W) := by
      rw [abs_mul]
      exact mul_le_mul (hc.inv i j) (hp _) (abs_nonneg _) hC.le
    exact (abs_sum₃ h).trans_eq (by ring)
  have hh (i j : I) : |H i j| ≤ (9 * K + 9 * C) * W ^ 2 := by
    have h := (cartesian_hess_bound (scalar_germ hx hu) hk hs i j).trans
      (mul_le_mul_of_nonneg_left hE hk)
    have h' (a : I) : |b.conn a i j x * p a| ≤ C * (3 * W) := by
      rw [abs_mul]
      exact mul_le_mul (hc.conn _ _ _) (hp _) (abs_nonneg _) hC.le
    unfold H
    rw [← hess_components D hx hu,Pi.sub_apply,Pi.sub_apply]
    apply (abs_sub _ _).trans
    apply (add_le_add h (abs_sum₃ h')).trans
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ C * W by positivity)]
  constructor
  · have he : D.laplacian u (c.chart.symm x) = d₂ (invAt b x) H :=
      c.intrinsicTrace_eq_coordinates D _ hx
    rw [he]
    have h (i j : I) : |b.inv i j x * H i j| ≤ C * ((9 * K + 9 * C) * W ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (hc.inv _ _) (hh _ _) (abs_nonneg _) hC.le
    apply (abs_sum₃ (fun i => abs_sum₃ (h i))).trans
    unfold derivativeCost W
    have hw'' := D.jangWeight_pos u (c.chart.symm x)
    linarith only [show 0 ≤ 9 * (9 * K + 9 * C) * (9 * C) ^ 2 *
      D.jangWeight u (c.chart.symm x) ^ 2 by positivity]
  · unfold Gradient.axial
    rw [← axial_tensor D hx hu]
    have h (i j : I) : |(mv (invAt b x) p i * mv (invAt b x) p j) * H i j| ≤
        (9 * C * W) ^ 2 * ((9 * K + 9 * C) * W ^ 2) := by
      rw [abs_mul,abs_mul,sq (9 * C * W)]
      exact mul_le_mul (mul_le_mul (hm _) (hm _) (abs_nonneg _) (by positivity))
        (hh _ _) (abs_nonneg _) (by positivity)
    apply (abs_sum₃ (fun i => abs_sum₃ (h i))).trans
    unfold derivativeCost W
    have hw'' := D.jangWeight_pos u (c.chart.symm x)
    linarith only [show 0 ≤ 9 * C * (9 * K + 9 * C) * D.jangWeight u (c.chart.symm x) ^ 4 by positivity]

end JSPPenrose.AMOuter.Chart
