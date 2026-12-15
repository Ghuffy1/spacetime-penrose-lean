import JSPPenrose.JetSlides
import JSPPenrose.JetActionIntegral
import JSPPenrose.JetBump

/-! Transport averaging gives smooth scalar densities for all components of an order one distribution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable {B : E → E →L[ℝ] F →L[ℝ] F} {a : E} (T : Transport B a)
  {f : E → F} {x y v : E} {t : ℝ}

variable {b : E → ℝ} {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S)
    {Ω : Set E} {c : F}
open scoped Instances

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [CompleteSpace F]

def density (T : Transport B a) (S : (E → F) → ℝ) (b : E → ℝ) (c : F) (y : E) :=
  S (fun z => spread T b (fun _ => c) (y,z))

include A in
omit [CompleteSpace F] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma density_reg (hb : ContDiff ℝ ∞ b) (c : F) :
    ContDiff ℝ ∞ (density T S b c) :=
  A.regular (spread_smooth T hb contDiff_const)

include A in
theorem represent (hB : ContDiff ℝ ∞ B) (hS : Equation B Ω S)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hi : (∫ v, b v) = 1)
    (hv : tsupport b ⊆ ball (0:E) T.r)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hx : tsupport g ⊆ ball a T.r)
    (hp : ∀ v ∈ tsupport b, ∀ x ∈ tsupport g, ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω)
    (c : F) : S (fun y => g y • c) = ∫ y, g y * density T S b c y := by
  let f := fun y => g y • c
  have hf : ContDiff ℝ ∞ f := hg.smul contDiff_const
  have ht : tsupport f ⊆ tsupport g := by
    apply closure_minimal _ (isClosed_tsupport g)
    intro y hy
    by_contra hn
    exact hy (by simp [f,image_eq_zero_of_notMem_tsupport hn])
  have hz (x : E) (h : x ∉ tsupport b) (y : E) : weighted T b f (x,y) = 0 := by
    simp [weighted,image_eq_zero_of_notMem_tsupport h]
  have hw (x : E) (h : x ∉ tsupport g) (y : E) : spread T b f (x,y) = 0 := by
    simp [spread,f,image_eq_zero_of_notMem_tsupport h]
  have he := A.swap (weighted_smooth T hb hf) hbc hz (spread_smooth T hb hf) hc hw
    (spread_integral T b f)
  rw [average_same T A hB hS hf (hc.of_isClosed_subset (isClosed_tsupport f) ht) (ht.trans hx)
    hi hv (fun v h y h' => hp v h y (ht h'))] at he
  refine he.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hs : ContDiff ℝ ∞ (fun z => spread T b (fun _ => c) (y,z)) :=
    (spread_smooth T hb contDiff_const).comp (contDiff_const.prodMk contDiff_id)
  unfold density
  dsimp only
  rw [← A.smul _ hs]
  apply congrArg S
  funext z
  simp [spread,f,smul_comm (g y)]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
