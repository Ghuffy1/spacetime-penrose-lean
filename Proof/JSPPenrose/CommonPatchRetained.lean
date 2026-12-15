import JSPPenrose.CommonPatchLeaf

/-! Restriction of an isometry to the open locus on which the ambient data equal the original data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

theorem sameNear_trans {a b c : SmoothInitialData M} (h : SameNear a b p) (g : SameNear b c p) :
    SameNear a c p :=
  ⟨(h.metric.and g.metric).mono fun _ he => he.1.trans he.2,
    (h.tensor.and g.tensor).mono fun _ he => he.1.trans he.2⟩

theorem sameNear_open (a b : SmoothInitialData N) : IsOpen {z | SameNear a b z} :=
  isOpen_iff_mem_nhds.mpr (fun _ h => SameNear.near h)

def CommonPatch.retained (B : CommonPatch data altered) (base : SmoothInitialData N) :
    CommonPatch data base where
  map := (B.map.symm.restrOpen {z | SameNear altered base z} (sameNear_open _ _)).symm
  smooth := B.smooth.mono (fun _ h => h.1)
  back := B.back.mono (fun _ h => h.1)
  metric := by
    intro q h v w
    have hm : SameNear altered base q := h.2
    exact (B.metric q h.1 v w).trans (by rw [hm.metric.self_of_nhds])
  tensor := by
    intro q h v w
    have hm : SameNear altered base q := h.2
    exact (B.tensor q h.1 v w).trans (by rw [hm.tensor.self_of_nhds])

theorem CommonPatch.mem_retained (B : CommonPatch data altered) (hp : p ∈ B.map.source)
    (h : SameNear altered base (B.map p)) : p ∈ (B.retained base).map.source :=
  ⟨hp,h⟩

theorem CommonPatch.retained_apply (B : CommonPatch data altered) (base : SmoothInitialData N)
    (p : M) : (B.retained base).map p = B.map p := rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
