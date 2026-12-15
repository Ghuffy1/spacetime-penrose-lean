import JSPPenrose.ExhaustionFluxBalance

/-! Continuous convergence on a compact set supplies a common bound for passing the test integrals to the limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes CoupledWarp


def MovingLimit {E : Type*} [TopologicalSpace E] (K : Set SpatialPoint)
    (f : ℕ → SpatialPoint → E) (g : SpatialPoint → E) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ y : ℕ → SpatialPoint, (∀ n, y n ∈ K) →
    ∀ x ∈ K, Tendsto y atTop (𝓝 x) → Tendsto (fun n => f (φ n) (y n)) atTop (𝓝 (g x))

theorem moving_of_uniform {E : Type*} [MetricSpace E] {K U : Set SpatialPoint}
    {f : ℕ → SpatialPoint → E} {g : SpatialPoint → E}
    (hg : ContinuousOn g U) (h : TendstoUniformlyOn f g atTop U) (sub : K ⊆ U) :
    MovingLimit K f g := by
  intro φ hφ y hy x hx lim
  have hh : TendstoUniformlyOn (f ∘ φ) g atTop U :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      hφ.eventually (Metric.tendstoUniformlyOn_iff.mp h ε he)
  exact hh.tendsto_comp (hg x (sub hx))
    (tendsto_inf.mpr ⟨lim,tendsto_principal.mpr (Eventually.of_forall fun n => sub (hy n))⟩)

theorem MovingLimit.bound {K : Set SpatialPoint} {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    (h : MovingLimit K f g) (hc : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ C := by
  by_contra hn
  have bad (n : ℕ) : ∃ m ≥ n, ∃ y ∈ K, (n : ℝ) < ‖f m y‖ := by
    by_contra hb
    push Not at hb
    exact hn ⟨n,eventually_atTop.mpr ⟨n,hb⟩⟩
  choose φ hφ y hy high using bad
  have esc : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨x,hx,ψ,inc,lim⟩ := hc.tendsto_subseq hy
  have a := h (φ ∘ ψ) (esc.comp inc.tendsto_atTop) (y ∘ ψ) (fun n => hy _) x hx lim
  obtain ⟨n,ge,lt⟩ := ((tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop).eventually
    (eventually_ge_atTop (‖g x‖+1)) |>.and
      (a.norm.eventually (gt_mem_nhds (lt_add_one (‖g x‖))))).exists
  exact (not_lt_of_ge ge) ((high (ψ n)).trans lt)

theorem MovingLimit.integral {K U : Set SpatialPoint} {f : ℕ → SpatialPoint → ℝ}
    {g : SpatialPoint → ℝ} (h : MovingLimit K f g)
    (hc : IsCompact K) (hu : MeasurableSet U) (sub : U ⊆ K)
    (reg : ∀ᶠ n in atTop, ContinuousOn (f n) U) :
    Tendsto (fun n => ∫ y in U, f n y) atTop (𝓝 (∫ y in U, g y)) := by
  obtain ⟨C,bd⟩ := h.bound hc
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono sub).trans_lt hc.measure_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (reg.mono (fun _ hn => hn.aestronglyMeasurable hu)) ?_ (integrable_const _) ?_
  · filter_upwards [bd] with n hn
    exact (ae_restrict_mem hu).mono (fun x hx => hn x (sub hx))
  filter_upwards [ae_restrict_mem hu] with x hx
  exact h id tendsto_id (fun _ => x) (fun _ => sub hx) _ (sub hx) tendsto_const_nhds

end JSPPenrose.FixedProfileJet.ExhaustionData
