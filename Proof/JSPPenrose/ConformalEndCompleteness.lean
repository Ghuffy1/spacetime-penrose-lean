module

public import JSPPenrose.ConformalCompleteness
public import JSPPenrose.EndCompactification

/-!
Transfer of scalar limits from the asymptotic coordinates to the manifold.
Compact complements of coordinate tails give the converse to the existing
properness of the inverse end chart. This supplies conformal completeness
directly from convergence to one in the selected end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ConnectedSpace M]

theorem tendsto_cocompact_iff_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (function : M → ℝ) (limit : ℝ) :
    Tendsto function (cocompact M) (𝓝 limit) ↔
      Tendsto (fun coordinate => function (endChart.chart.symm coordinate))
        (cocompact SpatialPoint) (𝓝 limit) := by
  constructor
  · intro hlimit
    exact hlimit.comp (endChart.inverse_tendsto_cocompact data hdecay)
  · intro hlimit
    rw [Metric.tendsto_nhds] at hlimit ⊢
    intro epsilon hepsilon
    obtain ⟨compactSet, hcompact, hbound⟩ := mem_cocompact.mp (hlimit epsilon hepsilon)
    obtain ⟨radius, _, hradiusBound⟩ := hcompact.isBounded.exists_pos_norm_le
    let cutoff := max endChart.radius radius
    have htail : endChart.outerTail cutoff ∈ cocompact M := by
      simpa only [compl_compl] using
        (endChart.isCompact_compl_outerTail data hdecay hcore (le_max_left _ _)).compl_mem_cocompact
    filter_upwards [htail] with point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ := hpoint
    apply hbound
    intro hmember
    exact (not_lt_of_ge ((hradiusBound coordinate hmember).trans (le_max_right _ _))) hcoordinate

theorem isComplete_conformal_of_coordinate_limit (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point)
    (hlimit : Tendsto (fun coordinate => factor (endChart.chart.symm coordinate))
      (cocompact SpatialPoint) (𝓝 1)) (hcomplete : data.IsComplete) :
    (data.conformal factor hsmooth hpositive).IsComplete :=
  data.isComplete_conformal_of_tendsto_one factor hsmooth hpositive
    ((endChart.tendsto_cocompact_iff_coordinates data hdecay hcore factor 1).mpr hlimit) hcomplete

end

end JSPPenrose.AsymptoticEnd
