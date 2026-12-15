import JSPPenrose.SupportEndLeaf

/-! One compact truncation contains every compact set with a nonpositive signed support bound on the prepared background. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem outer_barrier (P : ExhaustionData data) :
    ∀ᶠ r : ℝ in atTop, ∀ (Ω : Set M) (s k : ℝ), k ≤ 0 →
      LeafBarrier data s k Ω (interior (P.cut r))ᶜ := by
  have hd : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨R,hR,h₁⟩ := end_radial_condition (P:=P) (e:=P.c) (by simp) hd (by norm_num)
  obtain ⟨S,_,h₂⟩ := end_radial_condition (P:=P) (e:=P.b) (by simp) hd (by norm_num)
  filter_upwards [large_outer_radius P,eventually_ge_atTop R,eventually_ge_atTop S]
    with r hc hr hs Ω s k hk
  refine ⟨P.outerRadius,?_,?_⟩
  · intro p hp
    obtain ⟨_,e,he,hp'⟩ := hc p hp
    exact (outerRadius_near he hp').1.continuousWithinAt
  intro p hp
  obtain ⟨hle,e,he,hp'⟩ := hc p hp.2
  have hv : e.tensorInCoordinates data (e.chart p) = 0 ∧
      radialCondition (1/2) (e.metricInCoordinates data) (e.chart p) := by
    rw [outerRadius_eq he hp'] at hle
    rcases mem_insert_iff.mp he with rfl|he
    · exact (h₁ _ (hr.trans hle)).2
    rw [mem_singleton_iff] at he
    subst e
    exact (h₂ _ (hs.trans hle)).2
  obtain ⟨f,hf,hv',he',hO⟩ := P.outer_leaf (s:=s) he hp' (hR.trans_le hr) hle hd hk hv.1 hv.2
  exact ⟨P.geom.interior p,f,hf,hv',he',hO.mono fun _ ho _ => ho⟩

theorem compact_support_confinement (P : ExhaustionData data) :
    ∀ᶠ r : ℝ in atTop, ∀ (s k : ℝ), k ≤ 0 → ∀ D : Set M, IsCompact D →
      ExpansionBound data s k D → D ⊆ interior (P.cut r) := by
  filter_upwards [P.outer_barrier] with r hr s k hk D hc hd
  have h := (hr D s k hk).excludes hd (Subset.refl _) (hc.inter_right isOpen_interior.isClosed_compl)
  exact fun _ hp => not_not.mp (Set.disjoint_left.mp h hp)

end JSPPenrose.FixedProfileJet.ExhaustionData
