import JSPPenrose.BrayHalfOuterFlux
import JSPPenrose.BrayHalfTraceWeight

/-! Uniform trace bound for the small prescribed mean curvature exteriors. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfUniformTraceMeas : MeasurableSpace M := borel M
local instance BrayHalfUniformTraceBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}


variable {u ρ : M → ℝ}

def FluxBound (D : SmoothInitialData M) (g : M → ℝ) (O K : Set M) (a : ℝ) : Prop :=
  ∀ u w : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u → ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w →
    tsupport w ⊆ O → regularOn g w → (∀ x, w x ∈ Icc 0 (u x ^ 2)) →
    -(∫ x in outside g, normalDivergence D g w x ∂D.volume) ≤
      a * ∫ x in K ∩ outside g, density D u x ∂D.volume

theorem OuterCut.weighted [SigmaCompactSpace M] (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (hb : ∀ x, ρ x ∈ Icc (0:ℝ) 1)
    (he : ∀ x ∈ O, ρ x = 1)
    (ha : ∀ u, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u →
      ∀ x ∈ tsupport ρ, speed D (fun x => ρ x * u x ^ 2) x ≤ a * density D u x) :
    FluxBound D g O (tsupport ρ) a := by
  intro u w hu hw hs hr hn
  let θ := fun x => ρ x * u x ^ 2
  have hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ := hρ.mul (hu.pow 2)
  have hθ' : HasCompactSupport θ := hc.mul_right
  have hle (x : M) : w x ≤ θ x := by
    by_cases hx : x ∈ tsupport w
    · simpa only [θ,he x (hs hx),one_mul] using (hn x).2
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact mul_nonneg (hb x).1 (sq_nonneg _)
  have hw' : HasCompactSupport w := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport _ (show x ∈ support ρ from (he x (hs hx)).trans_ne one_ne_zero)
  refine (h.flux hH hi hw hw' hr (fun x => (hn x).1) hθ hθ' hle).trans ?_
  have hi₁ : IntegrableOn (speed D θ) (tsupport ρ) D.volume :=
    D.continuous_integrableOn_compact (D.defining_gradient_norm_continuous _ hθ) hc
  have hi₂ : IntegrableOn (density D u) (tsupport ρ) D.volume :=
    D.continuous_integrableOn_compact (density_continuous D hu) hc
  have heq : (∫ x in outside g, speed D θ x ∂D.volume) =
      ∫ x in tsupport ρ ∩ outside g, speed D θ x ∂D.volume := by
    rw [← Measure.restrict_restrict (isClosed_tsupport ρ).measurableSet]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hh => hx (tsupport_mul_subset_left (tsupport_speed D θ hh)))
  rw [heq,← integral_const_mul]
  apply integral_mono_ae (hi₁.mono_set inter_subset_left)
    ((hi₂.mono_set inter_subset_left).const_mul a)
  filter_upwards [ae_restrict_mem ((isClosed_tsupport ρ).measurableSet.inter
    (isOpen_lt continuous_const h.smooth.continuous).measurableSet)] with x hx
  exact ha u hu x hx.1

theorem PositiveExterior.trace [SigmaCompactSpace M] (h : PositiveExterior D Ω H c q E) :
    ∃ (O K : Set M) (a : ℝ), IsOpen O ∧ H ⊆ O ∧ O ⊆ K ∧ IsCompact K ∧ 0 < a ∧
      ∀ δ > (0:ℝ), ∃ k ∈ Ioo 0 δ, ∃ g, OuterCut D Ω H k g ∧ FluxBound D g O K a := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hl⟩ := exists_compact_superset h.window.1
  obtain ⟨ρ,he,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    h.window.1.isClosed hl (n:=(⊤ : ℕ∞))
  have hc : HasCompactSupport (ρ : M → ℝ) := hL.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz x hn)) hL.isClosed)
  obtain ⟨a,ha,hb'⟩ := weight_constant h.positive ρ.contMDiff hb hc
  let O := _root_.interior {x | ρ x = 1}
  have he' (x) (hx : x ∈ O) : ρ x = 1 := interior_subset hx
  refine ⟨O,tsupport (ρ : M → ℝ),a,isOpen_interior,fun x hx =>
    mem_interior_iff_mem_nhds.mpr (he.filter_mono (nhds_le_nhdsSet hx)),
    fun x hx => subset_tsupport _ (show x ∈ support (ρ : M → ℝ) from
      (he' x hx).trans_ne one_ne_zero),hc,ha,fun δ hδ => ?_⟩
  obtain ⟨k,hk,f,hf⟩ := h.outer_level hδ
  obtain ⟨g,hg⟩ := hf.define h.isOpen h.seam
  exact ⟨k,hk,g,hg,hg.weighted h.window.1 h.interior ρ.contMDiff hc hb he' hb'⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

