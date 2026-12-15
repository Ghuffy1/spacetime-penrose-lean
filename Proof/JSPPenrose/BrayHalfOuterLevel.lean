import JSPPenrose.BrayHalfOuterBound
import JSPPenrose.AMOuterRegularity

/-! Small generic levels give smooth barriers inside a fixed window and
quantitative control of all compactly supported tests outside. -/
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

local instance BrayHalfOuterLevelMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterLevelBorel : BorelSpace M := ⟨rfl⟩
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


structure OuterLevel (D : SmoothInitialData M) (Ω H : Set M) (k : ℝ) (f : M → ℝ) : Prop where
  cut : SmoothWindow.Cut f
  confined : SmoothWindow.body f ⊆ H
  inside : obstacle D ⊆ _root_.interior (SmoothWindow.body f)
  curvature : ∀ x, f x = 0 → D.levelMeanCurvature f x ≤ k
  control : ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ SmoothWindow.body f →
    Controlled D (Ω \ SmoothWindow.body f) (fun _ => 1) w

theorem PositiveExterior.outer_level [SigmaCompactSpace M] (h : PositiveExterior D Ω H c q E)
    (hδ : 0 < δ) : ∃ k ∈ Ioo 0 δ, ∃ f, OuterLevel D Ω H k f := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨O,ho,hho,he⟩ := h.large_window
  obtain ⟨d,hd,hm⟩ := ho.avoid isOpen_interior.isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hy => hx (h.window.inside hy))
  obtain ⟨B,hB,hfree⟩ := free_levels D 0
  obtain ⟨k,hk,hk'⟩ := (hB.dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (lt_min hδ hd))
  obtain ⟨hpos,hl⟩ := mem_Ioo.mp hk'
  have hsub : supportRegion D 0 k O ⊆ _root_.interior H := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp (hm k (hl.trans_le (min_le_right _ _)).le) hn hx
  have hkc := ho.1.of_isClosed_subset (supportRegion_closed D 0 k O)
    (supportRegion_subset _ _ _ ho.1.isClosed)
  obtain ⟨L,hr⟩ := AMOuter.room_interior hpos hkc (hsub.trans (interior_mono hho))
    (fun x _ => h.interior x)
  obtain ⟨f,hf,heq⟩ := hr.cut (hfree _ hk)
  have hin : obstacle D ⊆ _root_.interior (SmoothWindow.body f) := by
    rw [ho.eq,heq]
    exact hr.nested le_rfl hpos.le hpos
  have hc := heq.le.trans (hsub.trans interior_subset)
  refine ⟨k,⟨hpos,hl.trans_le (min_le_left _ _)⟩,f,hf,hc,hin,fun p hp => ?_,
    exterior_control h.interior h.zero ho.1.isClosed hpos.le heq
      (h.seam.trans (hin.trans interior_subset)) (he _ hc hf.compact.isClosed)⟩
  have hb : ExpansionBound D 0 k (SmoothWindow.body f) := by
    rw [heq]
    exact supportRegion_bound _ _ _ _
  have hmax : IsLocalMaxOn f (SmoothWindow.body f) p := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (show f y ≤ 0 from hy).trans_eq hp.symm
  simpa only [zero_mul,add_zero] using hb.maximum (h.interior p) hp.le
    ((hf.smooth p).of_le (by simp)) (hf.regular p hp) hmax

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

