import JSPPenrose.ExhaustionOscillation

/-! Simultaneous convergence on compact sets and reflection parity of the limits. -/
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
variable [T2Space M]
variable (P : ExhaustionData data)


structure LocalLimit where
  u : ℕ → P.Solution
  escape : Tendsto (fun n => (u n).r) atTop atTop
  F : M → ℝ
  Z : M → ℝ
  cf : Continuous F
  cz : Continuous Z
  conv : TendstoLocallyUniformly (fun n => P.values (u n)) (fun p => (F p,Z p)) atTop

variable {P}

theorem LocalLimit.uniform (G : P.LocalLimit) {K : Set M} (hk : IsCompact K) :
    TendstoUniformlyOn (fun n => P.values (G.u n)) (fun p => (G.F p,G.Z p)) atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    G.conv.tendstoLocallyUniformlyOn

theorem LocalLimit.at_point (G : P.LocalLimit) (x : M) :
    Tendsto (fun n => (G.u n).F x) atTop (𝓝 (G.F x)) ∧
    Tendsto (fun n => (G.u n).Z x) atTop (𝓝 (G.Z x)) := by
  have h := (G.uniform (isCompact_singleton (x := x))).tendsto_at (mem_singleton _)
  exact ⟨h.fst_nhds,h.snd_nhds⟩

theorem LocalLimit.inside (G : P.LocalLimit) {K : Set M} (hk : IsCompact K) :
    ∀ᶠ n in atTop, K ⊆ interior (P.cut (G.u n).r) :=
  G.escape.eventually (P.covers_compact hk)

theorem select_limit {J : SheetReflection data} {lower : ℝ} (available : P.Available J lower) :
    ∃ G : P.LocalLimit, (∀ x, G.F (J.map x) = -G.F x) ∧ (∀ x, G.Z (J.map x) = G.Z x) ∧
      (∀ i, ∀ x ∈ P.cut (G.u i).r, lower ≤ truncationHeight data (P.cut (G.u i).r)
        (G.u i).F (G.u i).Z P.n P.positive x) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp available
  choose u hr odd even bound using fun n : ℕ => hL (max L (n:ℝ)) (le_max_left _ _)
  have esc : Tendsto (fun n => (u n).r) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right L (n : ℝ)).trans_eq (hr n).symm)
      tendsto_natCast_atTop_atTop
  obtain ⟨g,hg,φ,hφ,h⟩ := P.value_compactness u esc
  let G : P.LocalLimit := ⟨u ∘ φ,esc.comp hφ.tendsto_atTop,
    (fun x => (g x).1),(fun x => (g x).2),hg.fst,hg.snd,h⟩
  refine ⟨G,?_,?_,?_⟩
  · intro x
    exact tendsto_nhds_unique (G.at_point (J.map x)).1
      ((G.at_point x).1.neg.congr (fun i => (odd (φ i) x).symm))
  · intro x
    exact tendsto_nhds_unique (G.at_point (J.map x)).2
      ((G.at_point x).2.congr (fun i => (even (φ i) x).symm))
  intro i
  change ∀ x ∈ P.cut (u (φ i)).r, lower ≤ truncationHeight data (P.cut (u (φ i)).r)
    (u (φ i)).F (u (φ i)).Z P.n P.positive x
  rw [hr (φ i)]
  exact bound (φ i)

end JSPPenrose.FixedProfileJet.ExhaustionData
