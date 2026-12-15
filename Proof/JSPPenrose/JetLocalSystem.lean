import JSPPenrose.JetLower

/-! A first order system specified by germ identities has a common open domain for all components. -/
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


open scoped Instances
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : C(K,E)} {Ω : Set E} {R : ι → (E → ℝ) →ₗ[ℝ] ℝ}

variable {e : κ → E} {l : κ → E →L[ℝ] ℝ} {C : ι → κ → ι → E → ℝ}

variable {a : E} {g h : E → ℝ} {U V W : (E → ℝ) → ℝ} {c : ℝ}

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

def SmoothActions (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (a : E) (Ω : Set E) : Prop :=
  ∃ r > (0:ℝ), ∀ i, ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      ∀ g : E → ℝ, Test (ball a r ∩ Ω) g → R i g = ∫ y, g y * u y

theorem local_system (A : ∀ i, Action p (R i))
    (h : ∀ i k, Lower R a Ω (fun g => R i (fun y => D g y (e k))))
    (he : ∀ v, (∑ k, l k v • e k) = v)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (ha : a ∈ closure Ω) : SmoothActions R a Ω := by
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr (h i)
  obtain ⟨r,hh,hr⟩ := (h₁.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  change 0 < r at hr
  choose c hs ht using hh
  have eq : Equations e c (ball a r ∩ Ω) R := fun i k g hg hk hq => ht i k g ⟨hg,hk,hq⟩
  have hcl : a ∈ closure (ball a r ∩ Ω) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp ha (min r ε) (lt_min hr hε)
    exact ⟨y,⟨mem_ball.mpr (by rw [dist_comm]; exact (lt_min_iff.mp hd).1),hy⟩,(lt_min_iff.mp hd).2⟩
  obtain ⟨s,hsp,hh⟩ := finite_regularity A hs eq he (isOpen_ball.inter ho)
    ((convex_ball a r).inter hc) hcl
  refine ⟨min s r,lt_min hsp hr,fun i => ?_⟩
  obtain ⟨u,hu,hf⟩ := hh i
  refine ⟨u,hu,fun g hg => hf _ hg.reg hg.compact ?_⟩
  intro y hy
  have h' := hg.supp hy
  exact ⟨ball_subset_ball (min_le_left s r) h'.1,
    ball_subset_ball (min_le_right s r) h'.1,h'.2⟩

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
