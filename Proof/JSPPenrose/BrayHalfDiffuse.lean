import JSPPenrose.BrayHalfCoarea
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The least weighted total variation of smooth transitions between the ends.
The initial comparison uses actual compact smooth cuts at almost every level. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open TopologicalSpace FixedProfileJet.ExhaustionData

theorem transition_exists [SigmaCompactSpace M]
    (hb : IsCompact (frontier Ω)) : ∃ f, Transition Ω f := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hfront⟩ := exists_compact_superset hb
  have hs : closure Ω \ interior K ⊆ interior Ω := by
    intro x hx
    by_contra hn
    exact hx.2 (hfront ⟨hx.1,hn⟩)
  obtain ⟨f,hone,hzero,hbnd⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) (isClosed_closure.sdiff isOpen_interior) hs (n := (⊤ : ℕ∞))
  refine ⟨f,f.property,hbnd,hzero,K,hK,fun x hx hn => ?_⟩
  exact hone.self_of_nhdsSet _ ⟨hx,fun hi => hn (interior_subset hi)⟩

namespace Diffuse

def speed (D : SmoothInitialData M) (f : M → ℝ) (x : M) : ℝ :=
  D.tangentNorm x (D.gradient f x)

omit [T2Space M] in
theorem speed_nonneg (D : SmoothInitialData M) (f : M → ℝ) (x : M) :
    0 ≤ speed D f x := D.tangentNorm_nonneg _ _

omit [T2Space M] in
theorem speed_zero (D : SmoothInitialData M) {x : M} {a : ℝ}
    (he : f =ᶠ[𝓝 x] fun _ => a) : speed D f x = 0 := by
  have hz : D.gradient f x = 0 := by
    rw [D.gradient_eq_of_eventuallyEq he,D.gradient_eq_zero_iff,mvfderiv_const]
  simp only [speed,hz,D.tangentNorm_zero]

theorem compact_speed (D : SmoothInitialData M) (h : Transition Ω f) :
    HasCompactSupport (speed D f) := by
  obtain ⟨K,hK,hf⟩ := h.tail
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  by_cases hs : x ∈ closure Ω
  · have hpos : {y | 0 < f y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const h.smooth.continuous).mem_nhds
        (show 0 < f x by rw [hf _ hs hn]; exact zero_lt_one)
    apply hx
    apply speed_zero D (a:=1)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn,hpos] with y hy hfy
    exact hf _ (subset_closure (by
      by_contra hno
      exact (ne_of_gt hfy) (h.zero _ hno))) hy
  apply hx
  apply speed_zero D (a:=0)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with y hy
  exact h.zero _ (fun ha => hy (subset_closure ha))

theorem integrable_speed (D : SmoothInitialData M) (h : Transition Ω f)
    {w : M → ℝ} (hw : Continuous w) : Integrable (fun x => w x * speed D f x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (hw.mul (D.defining_gradient_norm_continuous _ h.smooth)).integrable_of_hasCompactSupport
    (compact_speed D h).mul_left

def cost (D : SmoothInitialData M) (U f : M → ℝ) : ℝ :=
  ∫ x, U x ^ 4 * speed D f x ∂D.volume

def area (D : SmoothInitialData M) (Ω : Set M) (U : M → ℝ) : ℝ :=
  minimumEnclosingArea {f | Transition Ω f} (cost D U)

variable {U V : M → ℝ}

theorem cost_nonneg (D : SmoothInitialData M) (U f : M → ℝ) :
    0 ≤ cost D U f :=
  integral_nonneg fun x => mul_nonneg (by positivity) (speed_nonneg _ _ _)

theorem area_le (D : SmoothInitialData M) (U : M → ℝ) (h : Transition Ω f) :
    area D Ω U ≤ cost D U f :=
  minimumEnclosingArea_le_cut (fun _ _ => cost_nonneg _ _ _) h

theorem le_area (hne : ∃ f, Transition Ω f) {a : ℝ}
    (h : ∀ f, Transition Ω f → a ≤ cost D U f) : a ≤ area D Ω U := by
  apply le_csInf (Set.Nonempty.image (cost D U) (show {f | Transition Ω f}.Nonempty from hne))
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem near (D : SmoothInitialData M) (U : M → ℝ) (hne : ∃ f, Transition Ω f) {ε : ℝ}
    (hε : 0 < ε) : ∃ f, Transition Ω f ∧ cost D U f < area D Ω U + ε := by
  by_contra! h
  exact (lt_add_of_pos_right (area D Ω U) hε).not_ge (le_area hne h)

theorem mono_cost (D : SmoothInitialData M) (hf : Transition Ω f)
    (hu : Continuous U) (hv : Continuous V) (h : ∀ x, U x ^ 4 ≤ V x ^ 4) :
    cost D U f ≤ cost D V f :=
  integral_mono (integrable_speed D hf (hu.pow 4)) (integrable_speed D hf (hv.pow 4))
    fun x => mul_le_mul_of_nonneg_right (h x) (speed_nonneg _ _ _)

theorem initial [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hne : ∃ f, Transition Ω f) :
    halfArea D Ω ≤ area D Ω (fun _ => 1) := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 3) M
  apply le_area hne
  intro f hf
  have hint : Integrable (speed D f) D.volume := by
    simpa only [one_mul] using (integrable_speed D hf (w := fun _ => 1) continuous_const)
  have h := Slice.initial_bound D hi hf
  change ENNReal.ofReal _ ≤ ∫⁻ x, ENNReal.ofReal (speed D f x) ∂D.volume at h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (speed_nonneg D f))] at h
  simpa only [cost,one_pow,one_mul] using
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (speed_nonneg D f))).mp h

end Diffuse

end JSPPenrose.BrayHalf

