import JSPPenrose.SourceInteriorLimit

/-! Local convergence and a uniform mass bound control tests vanishing on the boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutTestLimitMeas : MeasurableSpace M := borel M
local instance CutTestLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem physical_error_bound (B : ℝ) (hb : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ i j : ℝ × A.Input, i.1 ∈ Icc (0:ℝ) 4 → j.1 ∈ Icc (0:ℝ) 4 →
      ‖i.2‖ ≤ B → ‖j.2‖ ≤ B →
        (∫ x in interior A.cut, A.physicalError i j x ∂data.volume) ≤ C := by
  obtain ⟨c,hc,h⟩ := A.response_integral B hb
  refine ⟨c+c,add_nonneg hc hc,?_⟩
  intro i j hi hj bi bj
  have fj := (A.response_source_integrable j.1 j.2).abs
  have fi := (A.response_source_integrable i.1 i.2).abs
  apply le_trans (integral_mono (A.physical_error_integrable i j) (fj.add fi)
    (fun _ => abs_sub _ _))
  simp only [Pi.add_apply]
  rw [integral_add fj fi]
  exact add_le_add (h j.1 hj j.2 bj) (h i.1 hi i.2 bi)

theorem test_integral_limit {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    {v : ℕ → A.Field} {z : A.Field} (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun n => ∫ x in interior A.cut, A.physicalError i (s n) x * |(v n).val x|
      ∂data.volume) atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC,hm⟩ := A.physical_error_bound B hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε / (4*(C+1))
  have hη : 0 < η := by unfold η; positivity
  have small : 2*η*C < ε/2 := by
    have eq : η * (4*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,hη]
  let K := {x ∈ A.cut | η ≤ |z.val x|}
  have hc : IsCompact K :=
    A.compact.of_isClosed_subset (A.compact.isClosed.isClosed_le continuousOn_const
      z.regular.continuousOn.abs) (fun _ hx => hx.1)
  have hi : K ⊆ interior A.cut := by
    intro x hx
    by_contra hn
    have h := hx.2
    rw [z.off _ hn,abs_zero] at h
    exact hη.not_ge h
  have lim := (A.source_interior_limit hs B hb hp hbi time bd hc hi).const_mul ‖z‖
  rw [mul_zero] at lim
  filter_upwards [Metric.tendsto_nhds.mp hv η hη,lim.eventually (gt_mem_nhds (half_pos he))]
    with n hn ht
  rw [dist_eq_norm] at hn
  let f := A.physicalError i (s n)
  let μ := data.volume.restrict (interior A.cut)
  have nn (x : M) : 0 ≤ f x := abs_nonneg _
  have ip : Integrable f μ := A.physical_error_integrable i (s n)
  have iq : Integrable (K.indicator f) μ := ip.indicator hc.measurableSet
  have pos (x : M) : 0 ≤ f x * |(v n).val x| := mul_nonneg (nn x) (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg pos)]
  apply lt_of_le_of_lt (b := ∫ x, 2*η*f x + ‖z‖*K.indicator f x ∂μ)
  · apply integral_mono_of_nonneg (Eventually.of_forall pos)
      ((ip.const_mul _).add (iq.const_mul _))
    filter_upwards [ae_restrict_mem (μ := data.volume) isOpen_interior.measurableSet] with x hx
    have diff : |(v n).val x - z.val x| ≤ η :=
      (((v n-z).norm_le_iff hη.le).mp hn.le x (interior_subset hx)).1
    have val := (abs_sub_abs_le_abs_sub ((v n).val x) (z.val x)).trans diff
    simp only [Pi.add_apply]
    by_cases hk : x ∈ K
    · rw [indicator_of_mem hk,← add_mul,mul_comm (f x)]
      apply mul_le_mul_of_nonneg_right _ (nn x)
      have hz := ((z.norm_le_iff (norm_nonneg z)).mp le_rfl x (interior_subset hx)).1
      linarith only [val,hz,hη]
    · rw [indicator_of_notMem hk,mul_zero,add_zero,mul_comm (f x)]
      apply mul_le_mul_of_nonneg_right _ (nn x)
      have hz : |z.val x| < η := lt_of_not_ge (fun h => hk ⟨interior_subset hx,h⟩)
      linarith only [val,hz]
  rw [integral_add (ip.const_mul _) (iq.const_mul _),integral_const_mul,integral_const_mul,
    integral_indicator hc.measurableSet,Measure.restrict_restrict_of_subset hi]
  have h1 := (mul_le_mul_of_nonneg_left (hm i (s n) hp (time n) hbi (bd n))
    (show 0 ≤ 2*η by positivity)).trans_lt small
  exact (add_lt_add h1 ht).trans_eq (add_halves ε)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
