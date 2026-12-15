import JSPPenrose.SupportHeightComparison

/-! A uniform one-sided estimate for all sufficiently large profile parameters on the chosen side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable [T2Space M] {J : SheetReflection data} {ε : ℝ}

theorem large_signed_trace (c b : SmoothCoordinateChart M)
    (hε : 0 < ε) (hs : |s| = 1) (hk : k < 0)
    (hΩ : ReflectiveSide J Ω) (he : ¬ NegativeSupportSet data s k Ω) :
    ∃ N : ℝ, ∀ Q : ExhaustionData data, Q.c = c → Q.b = b → N ≤ Q.n →
      Q.ε = ε → Q.τ = Deformation.capillarity ε Q.n →
      ∀ G : Q.LocalLimit, (∀ p, G.F (J.map p) = -G.F p) →
      (∀ p, -ε ≤ Q.height G.F G.Z p) →
        ∀ p ∈ Ω, k < s * Q.τ * G.F p := by
  by_contra! h
  choose Q hc hb hn ha ht G ho hf p hp hu using fun i : ℕ => h (i:ℝ)
  let T : TraceFamily data :=
    ⟨Q,G,fun i => (hc i).trans (hc 0).symm,fun i => (hb i).trans (hb 0).symm,
      ε,hε,ha,ht,tendsto_atTop_mono hn tendsto_natCast_atTop_atTop,hf⟩
  obtain ⟨i,hi⟩ := (T.eventually_above hs hΩ ho hk he).exists
  exact (hi (p i) (hp i)).not_ge (hu i)

omit [T2Space M] in
theorem NegativeSupportSet.mono_level {b : ℝ} (h : NegativeSupportSet data s k Ω) (hb : k ≤ b) :
    NegativeSupportSet data s b Ω := by
  obtain ⟨D,hd,hc,hi,he⟩ := h
  exact ⟨D,hd,hc,hi,he.mono_level hb⟩

theorem large_unsigned_trace (c b : SmoothCoordinateChart M)
    (hε : 0 < ε) {a : ℝ} (ha : 0 < a)
    (hΩ : ReflectiveSide J Ω) (hside : ∀ p, p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p)
    (he : ¬ NegativeSupportSet data 1 (-a) Ω)
    (hw : ¬ NegativeSupportSet data (-1) (-a) Ω) :
    ∃ N : ℝ, ∀ Q : ExhaustionData data, Q.c = c → Q.b = b → N ≤ Q.n →
      Q.ε = ε → Q.τ = Deformation.capillarity ε Q.n →
      ∀ G : Q.LocalLimit, (∀ p, G.F (J.map p) = -G.F p) →
      (∀ p, -ε ≤ Q.height G.F G.Z p) →
        ∀ p, |Q.τ * G.F p| < a := by
  obtain ⟨N,hN⟩ := large_signed_trace c b hε abs_one (neg_neg_of_pos ha) hΩ he
  obtain ⟨M,hM⟩ := large_signed_trace c b hε (by norm_num : |(-1:ℝ)| = 1)
    (neg_neg_of_pos ha) hΩ hw
  refine ⟨max N M,?_⟩
  intro Q hc hb hn he ht G ho hf
  have hi : ∀ p ∈ Ω, |Q.τ * G.F p| < a := by
    intro p hp
    have h₁ := hN Q hc hb (le_of_max_le_left hn) he ht G ho hf p hp
    have h₂ := hM Q hc hb (le_of_max_le_right hn) he ht G ho hf p hp
    rw [one_mul] at h₁
    rw [neg_one_mul,neg_mul,neg_lt_neg_iff] at h₂
    exact abs_lt.mpr ⟨h₁,h₂⟩
  intro p
  rcases hside p with h|h|h
  · exact hi p h
  · simpa only [ho,mul_neg,abs_neg] using hi _ h
  · have he' := ho p
    rw [h] at he'
    rw [show G.F p = 0 by linarith only [he'],mul_zero,abs_zero]
    exact ha

end JSPPenrose.FixedProfileJet.ExhaustionData
