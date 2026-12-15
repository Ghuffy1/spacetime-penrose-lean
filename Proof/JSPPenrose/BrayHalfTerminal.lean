import JSPPenrose.BrayHalfScaled

/-! A terminal comparison for finite conformal flows using Euclidean rearrangement.
The core radius and extension-energy cost are independent of the length of the flow.
No convergence or regularity of limiting horizons is used. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

/-- Finite discrete flows on one asymptotic chart, with a common distortion factor.
The last condition tests only ordinary coordinate spheres for each finite flow. -/
def EndTests (A E d K R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ n : ℕ, 0 < n ∧ ∃ a B C : ℕ → ℝ, DiscreteCharges E n a B C ∧ a n ≤ δ ∧
    ∃ L : Fin n → ℝ≥0, ∃ P : Fin n → Profile,
      (∀ i, Potential (adjusted d K C i) (L i) (P i)) ∧
      ∀ r > R, A ≤ d * coordinateSphereIntegral r
        (fun x => (blend (a n) (weight a) P x)^4) + δ

variable {A E d K R : ℝ}

namespace EndTests
variable (h : EndTests A E d K R)
include h

theorem nonneg : 0 ≤ E := by
  obtain ⟨n,hn,_,_,_,ht,_⟩ := h 1 one_pos
  exact ht.initial_nonneg hn

theorem bound_at (hd : 1 < d) (hk : 0 ≤ K) (hr : 0 < R) {ε : ℝ} (he : 0 < ε) :
    A/d ≤ ε + 4*Real.pi*(ε+ε+2*Real.sqrt (d*E/2))^4 := by
  have hd0 := zero_lt_one.trans hd
  have hE := h.nonneg
  let D := K+d*E/2
  let Z := 4*Real.pi*(ε+ε+2*Real.sqrt (d*E/2))^4
  have hD : 0 ≤ D := by unfold D; positivity
  by_contra! hbad
  have hgap : Z < A/d - ε := by unfold Z; linarith only [hbad]
  let G := A/d - ε - Z
  have hG : 0 < G := sub_pos.mpr hgap
  let S := max R ((D/ε)^2)
  have hS : 0 < S := hr.trans_le (le_max_left _ _)
  have hcost (r : ℝ) (hs : S < r) : D/Real.sqrt r ≤ ε := by
    have hu := (le_max_right R ((D/ε)^2)).trans hs.le
    have hv : D/ε ≤ Real.sqrt r :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hu))
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hS.trans hs))).mpr
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hv
  let T := S + (8*Real.pi*S^2*S)/G + 1
  have hT : S < T := by
    unfold T
    have : 0 < 8*Real.pi*S^2*S/G := by positivity
    linarith
  have ht := hS.trans hT
  have hsize : 8*Real.pi*S^2*S < G*(T-S) := by
    have heq : T-S = 8*Real.pi*S^2*S/G + 1 := by unfold T; ring
    rw [heq,mul_add,mul_div_cancel₀ _ hG.ne']
    linarith only [hG]
  have hx : 0 < Real.sqrt (2*T) := by positivity
  obtain ⟨n,hn,a,B,C,hm,hend,L,P,hp,ha⟩ :=
    h (min ε (ε / Real.sqrt (2*T))) (lt_min he (div_pos he hx))
  have hp' : P ∈ family (adjusted d K C) L := fun i => (hp i).mem_band
  have hw := hm.positive_weight
  obtain ⟨Q,hq,himprove,hb⟩ := rearrange (hm.nonneg_adjusted hd0 hk) hp'
    (hm.pos n le_rfl).le hw (2*T)
  have hend' := (le_div_iff₀ hx).mp (hend.trans (min_le_right _ _))
  have hA (r : ℝ) (hs : S < r) :
      A/d-ε ≤ coordinateSphereIntegral r (fun x => (blend (a n) (weight a) P x)^4) := by
    have hh := ha r ((le_max_left R ((D/ε)^2)).trans_lt hs)
    rw [sub_le_iff_le_add,div_le_iff₀ hd0]
    linarith only [hh,min_le_left ε (ε/Real.sqrt (2*T)),mul_le_mul_of_nonneg_right hd.le he.le]
  have hB (r : ℝ) (hs : S < r) (htr : r < 2*T) :
      coordinateSphereIntegral r (fun x => (blend (a n) (weight a) Q x)^4) ≤ Z :=
    hm.radial_area hE hd0 hk hq (hS.trans hs) htr hb hend' (hcost r hs)
  exact himprove.not_gt (score_comparison hp' hq hS hT hA hB (hm.blend_range hq) hgap hsize)

theorem bound (hd : 1 < d) (hk : 0 ≤ K) (hr : 0 < R) :
    A ≤ d * (16*Real.pi*(d*E)^2) := by
  let F := fun ε : ℝ => ε + 4*Real.pi*(ε+ε+2*Real.sqrt (d*E/2))^4
  have hc : Continuous F := by unfold F; fun_prop
  have hu : A/d ≤ F 0 := ge_of_tendsto
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    (eventually_mem_nhdsWithin.mono fun _ ht => h.bound_at hd hk hr ht)
  have hE := h.nonneg
  have hd0 := zero_lt_one.trans hd
  have he : F 0 = 16*Real.pi*(d*E)^2 := by
    unfold F
    rw [zero_add,zero_add,zero_add,mul_pow,show (4:ℕ) = 2*2 from rfl,
      pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity)]
    ring
  rw [he,div_le_iff₀ hd0] at hu
  rwa [mul_comm]
end EndTests

theorem terminal (h : ∀ d : ℝ, 1 < d → ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ EndTests A E d K R) :
    penroseAreaRadius A ≤ E := by
  have hE : 0 ≤ E := by
    obtain ⟨_,_,_,_,ht⟩ := h 2 (by norm_num)
    exact ht.nonneg
  have hc : Continuous (fun d : ℝ => d * (16*Real.pi*(d*E)^2)) := by fun_prop
  have hu : A ≤ 1 * (16*Real.pi*(1*E)^2) := by
    apply ge_of_tendsto ((hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨K,R,hk,hr,ht⟩ := h d hd
    exact ht.bound hd hk hr
  simp only [one_mul] at hu
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hE,(div_le_iff₀ (by positivity : 0 < 16*Real.pi)).mpr ?_⟩
  rwa [mul_comm]

end JSPPenrose.BrayHalf

