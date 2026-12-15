import JSPPenrose.KruskalExteriorData
import JSPPenrose.KruskalExteriorImmersion

/-! Schwarzschild realization of the original data from the static stationarity and horizon hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

theorem Original.regular (O : Original S d i) (hm : 0 < m) (E : Extension F i A) (p : M) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Space) ∞ A (i p) ∧
      Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) A (i p)) := by
  let c := O.chart C
  let g := coords F ∘ C.chart.chart.symm
  have hc : Coordinate c (i p) := O.coordinate C p
  have he : A =ᶠ[𝓝 (i p)] g ∘ c := by
    filter_upwards [O.openMap.isOpen_range.mem_nhds (Set.mem_range_self p)] with y hy
    obtain ⟨z,rfl⟩ := hy
    change A (i z) = coords F (C.chart.chart.symm (O.chart C (i z)))
    rw [O.chart_at,C.chart.chart.left_inv (C.mem z),E.inside]
  have hy : c (i p) ∈ C.chart.chart.target := by
    change O.chart C (i p) ∈ _
    rw [O.chart_at]
    exact C.chart.chart.map_source (C.mem p)
  have hj := C.chart.inverse_smooth.contMDiffAt (C.chart.chart.open_target.mem_nhds hy)
  have hg : ContDiffAt ℝ ∞ g (c (i p)) := polar_smooth F hm hj
  have hi : Function.Injective (fderiv ℝ g (c (i p))) :=
    polar_injective F hm hj (C.chart.inverseDifferential_injective hy)
  refine ⟨(hg.contMDiffAt.comp (i p) hc.reg).congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq,mfderiv_comp _ (hg.contMDiffAt.mdifferentiableAt (by simp))
    (hc.reg.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact hi.comp hc.invertible.injective

/-- A proper smooth spacelike embedding in mass-m Schwarzschild, recorded
in Kruskal coordinates, with both prescribed tensors on the original manifold. -/
structure Realizes (d : SmoothInitialData X) (m : ℝ) (A : X → Space) : Prop where
  mass : 0 < m
  proper : IsProperMap A
  embedding : Topology.IsClosedEmbedding A
  regular : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space) ∞ A
  immersion : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) A x)
  interior : ∀ x ∈ (𝓡∂ 3).interior X, AtExterior d m A x
  region : ∀ x ∈ (𝓡∂ 3).interior X, (A x).1.1 < 0 ∧ 0 < (A x).1.2 ∧ ‖(A x).2‖ = 1
  boundary : ∀ x ∈ (𝓡∂ 3).boundary X, AtSeam d m A x

theorem original_realizes (O : Original S d i) (h : P.Calibrated m)
    (L : PlacedAtlas S m i) (E : ClosedGraph F i A) : Realizes d m A := by
  have hb : ∀ x ∉ Set.range i, AtSeam d m A x := by
    intro y hy
    obtain ⟨D,c,H,hr⟩ := L y hy
    exact H.at_seam O (L.atlas O.openMap.isEmbedding) h E.toExtension hr
  have hr (x) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Space) ∞ A x ∧
      Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) A x) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨p,rfl⟩ := hx
      exact O.regular h.mass E.toExtension p
    exact (hb x hx).regular
  refine ⟨h.mass,E.proper,E.embedding,fun x => (hr x).1,fun x => (hr x).2,?_,?_,?_⟩
  · rw [← O.interior]
    rintro _ ⟨p,rfl⟩
    exact O.exterior_data E.toExtension p
  · rw [← O.interior]
    rintro _ ⟨p,rfl⟩
    exact E.exterior p
  intro x hx
  apply hb
  rw [O.interior]
  exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hx

end Patch

namespace Ambient
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X}  [NoncompactSpace X] [SigmaCompactSpace M] [Nonempty M]
  (B : Ambient P X ((1 / (4*m))^2))

theorem schwarzschild (hm : 0 < m) (J : (cone P (B.calibrate hm)).EuclideanEnd)
    (S : Slice P) (ht : S.twistFree) (O : Patch.Original S d B.j)
    (L : Patch.PlacedAtlas S m B.j) : ∃ A, Patch.Realizes d m A := by
  obtain ⟨_,C,F,A,E⟩ := B.closed_rigidity hm J S ht (L.atlas O.openMap.isEmbedding)
  exact ⟨A,Patch.original_realizes O (B.calibrate hm) L E⟩

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
