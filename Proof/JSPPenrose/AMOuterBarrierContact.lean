import JSPPenrose.AMOuterBarrierCutoff
import JSPPenrose.AMOuterBarrierProduct

/-! A local upper barrier with no restriction on boundary data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {T U : Set M} {a b : ℝ}

theorem Test.contact (h : Test D T χ) (hu : Continuous u)
    (hp : p ∈ T) (hx : 0 < χ p) (hh : 1 < χ p * (u p - a)) :
    ∃ y ∈ T, ∃ c : ℝ, 0 < χ y ∧ a < u y ∧ χ y * (u y - c) = 1 ∧
      IsLocalMax (fun z => χ z * (u z - c)) y := by
  let K := T ∩ {z | 0 ≤ χ z} ∩ {z | 1 ≤ χ z * (u z - a)}
  have hc : IsCompact K := (h.compact.inter_right (isClosed_le continuous_const h.smooth.continuous)).inter_right
    (isClosed_le continuous_const (h.smooth.continuous.mul (hu.sub continuous_const)))
  have hp' : p ∈ K := ⟨⟨hp,hx.le⟩,hh.le⟩
  have hpos (z : M) (hz : z ∈ K) : 0 < χ z := by
    have h1 : 1 ≤ χ z * (u z - a) := hz.2
    exact pos_of_mul_pos_left (zero_lt_one.trans_le h1)
      (pos_of_mul_pos_right (zero_lt_one.trans_le h1) hz.1.2).le
  let f := fun z => u z - 1 / χ z
  have hf : ContinuousOn f K := hu.continuousOn.sub
    (continuousOn_const.div h.smooth.continuous.continuousOn (fun z hz => (hpos z hz).ne'))
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨p,hp'⟩ hf
  have hxy := hpos y hy
  have hfy : a < f y := by
    apply lt_of_lt_of_le _ (hm hp')
    unfold f
    rw [lt_sub_comm,div_lt_iff₀ hx, mul_comm]
    exact hh
  have he : χ y * (u y - f y) = 1 := by
    dsimp [f]
    field_simp
    ring
  have hy' : 1 < χ y * (u y - a) := by
    exact he.symm.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_left hfy _) hxy)
  refine ⟨y,hy.1.1,f y,hxy,sub_pos.mp (pos_of_mul_pos_right
    (zero_lt_one.trans hy') hxy.le),he,?_⟩
  have hh' : ∀ᶠ z in 𝓝 y, 1 < χ z * (u z - a) :=
    (h.smooth.continuous.mul (hu.sub continuous_const)).continuousAt.eventually (lt_mem_nhds hy')
  filter_upwards [isOpen_interior.mem_nhds (h.inside y hy.1.1 hxy),
    h.smooth.continuous.continuousAt.eventually (lt_mem_nhds hxy),hh'] with z hz hz' hz''
  change χ z * (u z - f y) ≤ χ y * (u y - f y)
  have h1 : u z - 1 / χ z ≤ f y := hm ⟨⟨interior_subset hz,le_of_lt hz'⟩,hz''.le⟩
  rw [he,mul_comm,← le_div_iff₀ hz']
  linarith only [h1]

def ForcedAbove (D : SmoothInitialData M) (u : M → ℝ) (ν m A : ℝ) (p : M) : Prop :=
  (A + m * u p) * D.jangWeight u p ≤ L D u ν u p

theorem Test.barrier (h : Test D T χ) (hi : T ⊆ (𝓡∂ 3).interior M) :
    ∃ A > (0:ℝ), ∀ u : M → ℝ, ∀ ν m : ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u →
    0 ≤ ν → 0 < m → (∀ z ∈ T, ν * D.jangWeight u z ^ 3 ≤ 1) →
    (∀ z ∈ T, ForcedAbove D u ν m A z) →
    ∀ p ∈ T, m ≤ χ p → m * u p ≤ -1 := by
  obtain ⟨R,hR,hl⟩ := h.lower
  obtain ⟨C,_,hC,hb⟩ := compact_bounds D h.compact h.smooth 0
  have hcp := one_pos.trans_le hC
  let A := 3 + (4 + 4 * C) / R
  have hA : 2 < A := by dsimp only [A]; linarith only [show 0 < (4+4*C)/R by positivity]
  refine ⟨A,by linarith only [hA],?_⟩
  intro u ν m hu hν hm hv hf p hp hx
  by_contra! hn
  have hh : 1 < χ p * (u p - -2 / m) := by
    have h1 : 1 < m * (u p - -2 / m) := by
      rw [mul_sub,mul_div_cancel₀ _ hm.ne']
      linarith only [hn]
    have ht := pos_of_mul_pos_right (zero_lt_one.trans h1) hm.le
    exact h1.trans_le (mul_le_mul_of_nonneg_right hx ht.le)
  obtain ⟨y,hy,c,hyx,huy,he,hmy⟩ := h.contact hu.continuous hp (hm.trans_le hx) hh
  have hg := (shifted_contact D hu h.smooth (hi hy) hν hmy he hyx).1
  have hW := D.jangWeight_pos u y
  have hR' : R ≤ χ y ^ 2 * D.jangWeight u y := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (hl y hy).trans_eq hg
  have hw := barrier_bound (hb y hy) hν hu h.smooth (hi hy) (hv y hy) hmy he hyx (h.upper y hy)
  have hlf : (A + m * u y) * D.jangWeight u y ≤ L D u ν u y := hf y hy
  have hy' : -2 < m * u y := by
    rw [div_lt_iff₀ hm, mul_comm] at huy
    exact huy
  have hab : 4 + 4 * C < (A + m * u y) * R := by
    dsimp only [A]
    rw [add_mul, add_mul,div_mul_cancel₀ _ hR.ne']
    linarith only [mul_lt_mul_of_pos_right hy' hR,hR]
  have ha' := hab.trans_le (mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ A + m * u y by linarith only [hA,hy']))
  linarith only [ha',hw,mul_le_mul_of_nonneg_left hlf (sq_nonneg (χ y))]

end JSPPenrose.AMOuter.Gradient
