import JSPPenrose.CutTaper

/-! Normal orientation and uniform control of the speed on a narrowing collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


namespace Strip

variable (h : Strip d R g U K r) (hε : ε ∈ Ioc (0:ℝ) r)


omit [T2Space X] in
lemma vanish (D : SmoothInitialData X) (he : f =ᶠ[𝓝 x] fun _ => a) : speed D f x = 0 := by
  have hs : speed D f x ^ 2 = 0 := by
    rw [speed,D.tangentNorm_sq,D.gradient_pairing,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
    rfl
  exact sq_eq_zero_iff.mp hs

include h

omit [T2Space X] in
lemma unit (hx : x ∈ C.carrier) : speed d g x = 1 := by
  have hn : d.gradient g x = (R.outwardNormal d).value ⟨x,hx⟩ := h.normal ⟨x,hx⟩
  have hs : speed d g x ^ 2 = 1 := by
    rw [speed,d.tangentNorm_sq,hn]
    exact ((R.outwardNormal d).isUnitNormal ⟨x,hx⟩).1
  exact (sq_eq_one_iff.mp hs).resolve_right (by
    have : 0 ≤ speed d g x := d.tangentNorm_nonneg _ _
    linarith)

include hε

lemma direction (x : X) :
    ∂₃ (taper R g U ε) x (d.gradient g x) =
      -(speed d g x * speed d (taper R g U ε) x) := by
  by_cases hx : x ∈ K
  · have he := h.local_eq ε (h.core hx)
    unfold speed
    rw [← d.gradient_pairing,d.gradient_eq_of_eventuallyEq he,
      d.gradient_smooth_scalar_comp (down_smooth ε) h.smooth,
      map_smul,_root_.smul_apply,smul_eq_mul,← d.tangentNorm_sq,d.tangentNorm_smul,
      abs_of_nonpos (down_mono hε.1).deriv_nonpos]
    ring
  have he := h.constant hε hx
  rw [vanish d he,mul_zero,neg_zero,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
  rfl

lemma active (hx : speed d (taper R g U ε) x ≠ 0) :
    x ∈ K ∧ g x ∈ Icc (0:ℝ) ε := by
  have hk : x ∈ K := of_not_not fun hn => hx (vanish d (h.constant hε hn))
  refine ⟨hk,?_,?_⟩
  · by_contra! hs
    apply hx
    apply vanish d (a:=1)
    filter_upwards [h.local_eq ε (h.core hk),h.smooth.continuous.continuousAt.eventually
      (gt_mem_nhds hs)] with y hy hy'
    exact hy.trans (down_left hε.1 hy'.le)
  by_contra! hs
  apply hx
  apply vanish d (a:=0)
  filter_upwards [h.local_eq ε (h.core hk),h.smooth.continuous.continuousAt.eventually
    (lt_mem_nhds hs)] with y hy hy'
  exact hy.trans (down_right hε.1 hy'.le)

omit hε in
lemma uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : X, speed d (taper R g U ε) x ≠ 0 →
      |speed d g x - 1| < δ := by
  let B := K ∩ {y | δ ≤ |speed d g y - 1|}
  have hc : IsCompact B := h.compact.inter_right
    (isClosed_le continuous_const ((speed_cont d h.smooth).sub continuous_const).abs)
  have he : 0 ∉ g '' B := by
    rintro ⟨x,⟨hx,hy⟩,hz⟩
    have hi := h.unit (h.carrier x (h.core hx) hz)
    exact hδ.not_ge (by simpa [hi] using hy)
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp
    ((hc.image h.smooth.continuous).isClosed.isOpen_compl.mem_nhds he)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds h.radius).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with ε hε he₀ he₁
  intro x hx
  obtain ⟨hk,hl,hu⟩ := h.active ⟨hε,he₀.le⟩ hx
  by_contra! hn
  have hm : g x ∈ ball (0:ℝ) a := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hl]
    exact hu.trans_lt he₁
  exact hb hm ⟨x,⟨hk,hn⟩,rfl⟩

end Strip


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
