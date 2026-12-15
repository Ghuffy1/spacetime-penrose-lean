module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Sequences

/-!
A compact subset of L2 has uniformly small L2 restrictions to sets of
small measure. The proof passes a hypothetically violating sequence to
an L2 limit and applies the existing uniform-integrability theorem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace JSPPenrose

theorem exists_small_set_eLpNorm_bound_of_isCompact
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {measure : Measure X} {compact : Set (Lp F 2 measure)} (hcompact : IsCompact compact)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ value ∈ compact, ∀ subset : Set X,
      measure subset ≤ ENNReal.ofReal delta →
        (eLpNorm (value : X → F) 2 (measure.restrict subset)).toReal ≤ epsilon := by
  classical
  by_contra! hnot
  have hexists (index : ℕ) : ∃ value ∈ compact, ∃ subset : Set X,
      measure subset ≤ ENNReal.ofReal (1 / (index + 1 : ℝ)) ∧
        epsilon < (eLpNorm (value : X → F) 2 (measure.restrict subset)).toReal :=
    hnot (1 / (index + 1 : ℝ)) (by positivity)
  choose values hvalues subsets hmeasure hlarge using hexists
  obtain ⟨limit, hlimit, indices, hindices, hconvergence⟩ := hcompact.tendsto_subseq hvalues
  have hnormConvergence : Tendsto
      (fun index => eLpNorm ((values (indices index) : X → F) - (limit : X → F)) 2 measure)
      atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hconvergence
  have huniform : UnifIntegrable (fun index => (values (indices index) : X → F)) 2 measure :=
    unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num)
      (fun _ => Lp.memLp _) (Lp.memLp limit) hnormConvergence
  obtain ⟨delta, hdelta, hsmall⟩ := unifIntegrable_iff.mp huniform
    (ENNReal.ofReal epsilon) (ENNReal.ofReal_pos.mpr hepsilon)
  have hmeasureZero : Tendsto
      (fun index : ℕ => ENNReal.ofReal (1 / (indices index + 1 : ℝ))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto 0 |>.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hindices.tendsto_atTop)
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using h
  obtain ⟨index, hindex⟩ :=
    (hmeasureZero.eventually (gt_mem_nhds hdelta)).exists
  have hbound := hsmall index (subsets (indices index))
    ((hmeasure (indices index)).trans hindex.le)
  have hboundReal : (eLpNorm (values (indices index) : X → F) 2
      (measure.restrict (subsets (indices index)))).toReal ≤ epsilon := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hepsilon.le)
  exact (not_lt_of_ge hboundReal) (hlarge (indices index))

end JSPPenrose
