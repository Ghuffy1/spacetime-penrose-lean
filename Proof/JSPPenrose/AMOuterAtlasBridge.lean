import JSPPenrose.AMOuterApproach
import JSPPenrose.AMOuterAtlasBounds

/-! The unforced steep strips from a fixed room satisfy the coordinate atlas estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open JSPPenrose.AMOuter.Curvature.Sheets
variable {H : Set M} {S : Set SpatialPoint} {z : SpatialPoint}
variable [T2Space M] {I O : Set M}

namespace Approximation
variable (P : Approximation data s l k I O H)
open JSPPenrose.AMOuter JSPPenrose.AMOuter.Curvature

def functions (c : SmoothCoordinateChart M) : Seq := fun n => P.f n ∘ c.chart.symm

omit [T2Space M] in
theorem small (n : ℕ) : |P.m n| ≤ 1 := by
  rw [abs_of_pos (P.layer n).solution.mass]
  exact (P.layer n).small.trans ((P.upper n).trans (by norm_num))

omit [T2Space M] in
theorem height (n : ℕ) : |P.m n * P.z n| ≤ 1 := by
  have h := (P.layer n).near (P.z n) (by simp)
  rw [abs_le] at h ⊢
  constructor <;> linarith [P.upper n,P.positive n]

omit [T2Space M] in
theorem mass_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, P.m n ≤ δ := by
  filter_upwards [P.vanishes.eventually (ge_mem_nhds hδ)] with n hn
  exact (P.layer n).small.trans hn

theorem atlas (hx : x ∈ c.chart.target) (hb : c.chart.symm x ∈ interior (band I O))
    (hm : c.metricInCoordinates data x = 1) :
    ∃ R C, Atlas (P.slices c) (Chart.background c (data.affineSecondFundamental (-s) (k/2)))
      x (P.functions c) P.ν P.m P.z R C := by
  let D := data.affineSecondFundamental (-s) (k/2)
  have hD : c.metricInCoordinates D x = 1 := hm
  have hc : IsCompact (band I O) := P.room.outer.diff isOpen_interior
  obtain ⟨δ,C,hδ,hC,hd,hb'⟩ := Chart.strip_estimate hc hx hb hD
  have hnorm := Chart.normalized hx hm
  obtain ⟨R,hR,ht⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hδ) ((Chart.upper_inv hnorm).and (Chart.diagonal hx hm)))
  have hz {y : SpatialPoint} (h : y ∈ ball x R) :
      y ∈ c.chart.target ∧ c.chart.symm y ∈ band I O := by
    have hv := hd y (ball_subset_closedBall (ball_subset_ball (by linarith : δ ≤ 2*δ) (ht h).1))
    exact ⟨hv.1,interior_subset hv.2⟩
  have hs (n : ℕ) (y : SpatialPoint) (h : y ∈ ball x R) : Germ (P.functions c n) y :=
    Chart.scalar_germ (hz h).1 (P.layer n).solution.smooth
  refine ⟨R,C+1,hR,by positivity,Chart.normalized hx hD,?_,P.small,P.height,
    fun n => (P.layer n).solution.visc.le,hs,?_,?_,?_,?_,?_⟩
  · filter_upwards [c.chart.open_target.mem_nhds hx] with y hy using Chart.inv_sym D hy
  · exact fun n _ h => P.level n (hz h).1 (hz h).2
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn y hy h
    apply Chart.lower_slope (hz hy).1 (ht hy).2.1 (P.layer n).solution.smooth
    have he := (P.level n (hz hy).1 (hz hy).2).mp h
    exact (show (2:ℝ) ≤ n by exact_mod_cast hn).trans
      ((P.layer n).steep _ (hz hy).2 (by simp [he])).le
  · filter_upwards [P.mass_small hδ] with n hn y hy ha
    have hh := hb' _ _ _ _ (P.layer n).solution hn y (ht hy).1 ha
    have h0 := (size_data (hs n y hy)).2.1
    change origCurv (P.functions c n) y + origGrad (P.functions c n) y ≤ C at hh
    nlinarith only [hh,h0,hC,sq_nonneg C]
  · intro n y hy ha
    have U := (P.layer n).solution
    exact (Chart.solution (hz hy).1 U.smooth (U.equation _ (hz hy).2
      (ha.trans (by norm_num)))).2.2
  · intro j
    refine ⟨3^j,?_⟩
    filter_upwards [eventually_ge_atTop j] with n hn y hy _
    exact Chart.coordinate_viscosity (hz hy).1 (ht hy).2.2 (P.layer n).solution.smooth
      (P.layer n).solution.visc.le hn
      (((P.layer n).high _ (hz hy).2).trans ((P.upper n).trans (by norm_num)))

end Approximation

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
