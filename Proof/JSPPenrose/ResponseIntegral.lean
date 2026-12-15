import JSPPenrose.ResponseIntegralLocal

/-! A finite cover converts local Morrey control to a single bound on the physical scalar load of the entire cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseIntegralMeas : MeasurableSpace M := borel M
local instance ResponseIntegralBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem cut_volume_lt_top : data.volume (interior A.cut) < ⊤ := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (measure_mono interior_subset).trans_lt A.compact.measure_lt_top

variable [ConnectedSpace M]

theorem response_source_integrable (s : ℝ) (Z : A.Input) :
    IntegrableOn (A.responseSource s Z) (interior A.cut) data.volume := by
  let : IsFiniteMeasure (data.volume.restrict (interior A.cut)) :=
    isFiniteMeasure_restrict.mpr A.cut_volume_lt_top.ne
  obtain ⟨_,e,_⟩ := (A.solve_spec s (A.decode Z)).second
  have h : MemLp (-(A.responseSource s Z)) 2 (data.volume.restrict (interior A.cut)) :=
    (memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).mp e.source_mem
  simpa only [IntegrableOn,neg_neg] using (h.integrable (by norm_num)).neg

theorem response_integral (B : ℝ) (hb : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      (∫ x in interior A.cut, |A.responseSource s Z x| ∂data.volume) ≤ C := by
  classical
  choose W op hit C nonneg bound using (fun p : A.cut => A.response_integral_local B hb p p.2)
  obtain ⟨t,cover⟩ := A.compact.elim_finite_subcover W op (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hit ⟨x,hx⟩⟩)
  refine ⟨∑ p ∈ t, C p, Finset.sum_nonneg (fun p _ => nonneg p),?_⟩
  intro s hs Z hZ
  let S := fun x => |A.responseSource s Z x|
  let F (p : A.cut) := (W p).indicator S
  let μ := data.volume.restrict (interior A.cut)
  have iS : Integrable S μ := (A.response_source_integrable s Z).abs
  have integrable (p : A.cut) : Integrable (F p) μ := iS.indicator (op p).measurableSet
  have add : Integrable (fun x => ∑ p ∈ t, F p x) μ :=
    integrable_finsetSum t (fun p _ => integrable p)
  calc
    _ ≤ ∫ x, ∑ p ∈ t, F p x ∂μ := by
      apply integral_mono_ae iS add
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp (cover (interior_subset hx))
      obtain ⟨ht,hw⟩ := mem_iUnion.mp hp
      have nn (q : A.cut) (_ : q ∈ t) : 0 ≤ F q x := by
        by_cases h : x ∈ W q
        · simp only [F,indicator_of_mem h,S,abs_nonneg]
        simp only [F,indicator_of_notMem h,le_refl]
      exact (indicator_of_mem hw S).symm.le.trans (Finset.single_le_sum nn ht)
    _ = ∑ p ∈ t, ∫ x in interior A.cut, F p x ∂data.volume :=
      integral_finsetSum _ (fun p _ => integrable p)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      unfold F
      rw [setIntegral_indicator (op p).measurableSet,inter_comm]
      exact bound p s hs Z hZ

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
