import JSPPenrose.PatchTimeLevels
import JSPPenrose.FaceInsertion

/-! Local isometry from the original closed strip to the normal tube and the level identities it induces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace S] in
theorem time_map_back {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 3) V]
    (A : OpenPartialHomeomorph V (ℝ × S)) (B : OpenPartialHomeomorph (ℝ × S) M)
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ A.symm A.target)
    (hB : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ B.symm B.target) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (A.trans B).symm (A.trans B).target :=
  hA.comp (hB.mono (fun _ h => h.1)) (fun _ h => h.2)

def FaceTube.stripMap (T : FaceTube X) : OpenPartialHomeomorph (S × Icc a b) M :=
  ProductCollar.compactTimeChart.trans T.chart

omit [CompactSpace S] in
theorem FaceTube.stripMap_smooth (T : FaceTube X) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (T.stripMap (a := a) (b := b)) (T.stripMap (a:=a) (b:=b)).source :=
  T.forward.comp ((ProductCollar.compactTimeChart_smooth (nativeLeft := a) (nativeRight := b)).mono (fun _ h => h.1)) (fun _ h => h.2)

omit [CompactSpace S] in
theorem FaceTube.stripMap_inverse_smooth (T : FaceTube X) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (T.stripMap (a := a) (b := b)).symm (T.stripMap (a := a) (b := b)).target :=
  time_map_back ProductCollar.compactTimeChart T.chart ProductCollar.compactTimeChart_inverse_smooth T.backward

def FaceTube.originalPatch (T : FaceTube X) (ha : -T.width < a) (hb : b < T.width) :
    CommonPatch data (T.original ha hb) where
  map := (T.stripMap (a := a) (b := b)).symm
  smooth := T.stripMap_inverse_smooth (a := a) (b := b)
  back := T.stripMap_smooth (a := a) (b := b)
  metric := fun q _ v w => (compactInitialData_fields data T.chart T.forward T.backward (T.contains ha hb) q v w).1.symm
  tensor := fun q _ v w => (compactInitialData_fields data T.chart T.forward T.backward (T.contains ha hb) q v w).2.symm

omit [CompactSpace S] in
theorem interiorChart_at (p : S × Icc a b) (h₁ : a < compactTime p) (h₂ : compactTime p < b) :
    p ∈ (ProductCollar.interiorChart (left := a) (right := b) p.1).chart.source := by
  rw [ProductCollar.interiorChart_source]
  exact ⟨mem_chart_source _ _,h₁,h₂⟩

theorem FaceTube.original_level (T : FaceTube X) (ha : -T.width < a) (hb : b < T.width)
    (p : S × Icc a b) (h₁ : a < compactTime p) (h₂ : compactTime p < b) (s : ℝ) :
    signedLevel data s (collarTime T.chart) (compactMap T.chart p) =
      signedLevel (T.original ha hb) s compactTime p ∧
      (mvfderiv (I:=𝓡∂ 3) (collarTime T.chart) (compactMap T.chart p) ≠ 0 ↔
        mvfderiv (I:=𝓡∂ 3) compactTime p ≠ 0) := by
  have hp : p ∈ (T.originalPatch ha hb).map.target := by
    refine ⟨?_,T.contains ha hb p⟩
    change p ∈ ProductCollar.compactTimeChart.source
    rw [ProductCollar.compactTimeChart_source]
    exact ⟨h₁,h₂⟩
  have hf := (collarTime_smooth T.chart T.backward).contMDiffAt
    (T.chart.open_target.mem_nhds (T.chart.map_source (T.contains ha hb p)))
  refine (T.originalPatch ha hb).level (e := ProductCollar.interiorChart p.1)
    (f := collarTime T.chart) (g₀ := compactTime) s hp (interiorChart_at p h₁ h₂)
    (hf.of_le (by simp)) ((compactTime_smooth.of_le (by simp)).contMDiffAt) ?_
  apply Eventually.of_forall
  intro z
  change (T.chart.symm (T.chart (timeFirstInclusion z))).1 = _
  rw [T.chart.left_inv (T.contains ha hb z)]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
