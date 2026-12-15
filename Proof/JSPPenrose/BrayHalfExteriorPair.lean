import JSPPenrose.BrayHalfExteriorRise

/-! Pairing two copies at a common boundary keeps one half the exterior spectral bound. -/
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

local instance BrayHalfExteriorPairMeas : MeasurableSpace M := borel M
local instance BrayHalfExteriorPairBorel : BorelSpace M := ⟨rfl⟩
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

variable {u v : M → ℝ} {m B : ℝ}


def exteriorEnergy (D : SmoothInitialData M) (g u : M → ℝ) : ℝ :=
  ∫ x in outside g, density D u x ∂D.volume

omit [T2Space M] in
theorem density_zero (D : SmoothInitialData M) (hx : p ∉ tsupport u) :
    density D u p = 0 := by
  rw [density,speed_zero D (notMem_tsupport_iff_eventuallyEq.mp hx),
    image_eq_zero_of_notMem_tsupport hx]
  ring

theorem OuterCut.value_bound (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hp : ∀ x, 0 < D.scalarCurvature x) (hr : Integrable D.scalarCurvature D.volume)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w)
    (hu : EndValue (outside g) u 1) (hz : ∀ x, g x = 0 → u x = 0) :
    B ≤ exteriorEnergy D g u := by
  have hl : Tendsto (fun a => normalizer a ^ 2 * B) (𝓝[>] (0:ℝ)) (𝓝 B) := by
    simpa only [one_pow,one_mul] using (normalizer_limit.pow 2).mul_const B
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha'
  have ht : a ∈ Ioo (0:ℝ) (1/2) := ⟨ha,ha'⟩
  obtain ⟨hw,hd⟩ := h.rise_datum hH hu hz ht
  have hs := exteriorRise_support h.smooth hu.smooth.continuous hz ht.1
  have hv : EndValue (outside g) (exteriorRise g u a) 1 := by
    obtain ⟨K,hK,hk⟩ := hw.tail
    refine ⟨hw.smooth,K,hK,fun x hx hn => hk x (subset_closure ?_) hn⟩
    exact (h.inside (outside_closure h.smooth (subset_closure hx))).1
  refine (mul_le_mul_of_nonneg_left (hb _ hw hd) (sq_nonneg _)).trans ?_
  have he : scalarEnergy D (exteriorRise g u a) = exteriorEnergy D g (exteriorRise g u a) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => density_zero D (fun ht => hx (hs ht)))).symm
  rw [he,exteriorEnergy,exteriorEnergy,← integral_const_mul]
  apply integral_mono_ae ((hv.integrable (outside_open h.smooth) hr).const_mul _)
    (hu.integrable (outside_open h.smooth) hr)
  filter_upwards [ae_restrict_mem (outside_open h.smooth).measurableSet] with x hx
  exact exteriorRise_density hp h.smooth hu.smooth ht hx

theorem OuterCut.scaled_bound (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hp : ∀ x, 0 < D.scalarCurvature x) (hr : Integrable D.scalarCurvature D.volume)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w)
    (hu : EndValue (outside g) u m) (hz : ∀ x, g x = 0 → u x = 0) :
    m^2 * B ≤ exteriorEnergy D g u := by
  by_cases hm : m = 0
  · rw [hm,zero_pow two_ne_zero,zero_mul]
    exact integral_nonneg (density_nn hp u)
  have he := h.value_bound hH hp hr hb (hu.normalize hm) (fun x hx => by simp [hz x hx])
  simp only [exteriorEnergy,density_scale D hu.smooth,integral_const_mul,inv_pow] at he
  exact (le_inv_mul_iff₀ (sq_pos_of_ne_zero hm)).mp he

theorem OuterCut.pair_bound (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hp : ∀ x, 0 < D.scalarCurvature x) (hr : Integrable D.scalarCurvature D.volume)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w)
    (hu : EndValue (outside g) u m) (hv : EndValue (outside g) v 0)
    (hz : ∀ x, g x = 0 → u x = v x) :
    m^2 * B ≤ 2 * (exteriorEnergy D g u + exteriorEnergy D g v) := by
  have ho := outside_open h.smooth
  have he := h.scaled_bound hH hp hr hb (hu.sub hv) (fun x hx => sub_eq_zero.mpr (hz _ hx))
  refine he.trans ?_
  unfold exteriorEnergy
  have hi := hu.integrable ho hr
  have hj := hv.integrable ho hr
  rw [← integral_add hi hj,← integral_const_mul]
  exact integral_mono ((hu.sub hv).integrable ho hr)
    ((hi.add hj).const_mul 2) (fun x => density_sub D hp hu.smooth hv.smooth x)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

