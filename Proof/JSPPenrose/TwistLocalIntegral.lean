import JSPPenrose.TwistBifurcate

/-! Local integrability across both sorts of horizon and across the interior null set. -/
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

open ContinuousLinearMap
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X} {R : Potentials d}

open Twist

variable {c : X → SpatialPoint}

theorem BoundaryLaws.defect_bound (B : D.BoundaryLaws m future K) (hm : 0 < m)
    (A : D.Placed i x c) (O : Restriction S R i) (H : Equations R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[Set.range i] x, defect R z ≤ C := by
  have hc : D.Controlled R i := by
    rcases B.branches hm with ⟨_,h⟩ | h
    · exact regular_current h O H
    obtain ⟨a,Y,hf⟩ := factors h
    exact hf.controlled O H
  obtain ⟨f,hf,he⟩ := hc
  refine ⟨|f D.p| + 1,by positivity,?_⟩
  rw [nhdsWithin,← map_comap,← A.fills O.openMap.injective,eventually_map,eventually_map]
  filter_upwards [he,D.side_current O H,(hf.abs.eventually (gt_mem_nhds
    (lt_add_one |f D.p|))).filter_mono nhdsWithin_le_nhds] with y hy hN hh
  have hp : 0 < R.N (i (D.j y)) := by rw [O.norm]; exact (P.bounds _).1
  have hn : R.N (i (D.j y)) = D.N y := hN.1
  rw [← hn] at hy
  change |normalCurrent R (i (D.j y))| / R.N (i (D.j y)) ^ 2 ≤ _
  rw [hy,abs_mul,abs_of_pos (sq_pos_of_pos hp),mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]
  exact hh.le

end Patch
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X} {R : Potentials d}



variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

theorem Restriction.integrable_defect (O : Restriction S R i) (H : Twist.Equations R)
    (e : AsymptoticEnd X) (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (image : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x})
    (faces : SignedFaces S i m) : LocallyIntegrable (Twist.defect R) d.volume := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have h0 (z : X) (hz : z ∉ (𝓡∂ 3).interior X) : R.N z = 0 := by
    obtain ⟨_,_,_,_,A,B⟩ := faces z hz
    exact B.value A O
  intro z
  by_cases hz : z ∈ (𝓡∂ 3).interior X
  · have ho : IsOpen ((𝓡∂ 3).interior X) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
    obtain ⟨K,hk,hs,hc⟩ := local_compact_nhds (ho.mem_nhds hz)
    exact ⟨K,hk,H.interior_integral e hu hc hs⟩
  obtain ⟨D,c,f,K,A,B⟩ := faces z hz
  obtain ⟨C,hC,h⟩ := B.defect_bound hm A O H
  have hb : ∀ᶠ y in 𝓝 z, Twist.defect R y ≤ C := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
    by_cases hn : R.N y = 0
    · simpa [Twist.defect,hn] using hC.le
    apply hy
    rw [image]
    exact ⟨Classical.byContradiction fun he => hn (h0 y he),lt_of_le_of_ne (H.active y).2.1 (Ne.symm hn)⟩
  obtain ⟨K',hk,hs,hc⟩ := local_compact_nhds hb
  refine ⟨K',hk,?_⟩
  have hi := (continuousOn_const (c := C)).integrableOn_compact (μ := d.volume) hc
  apply hi.mono' (Twist.measurable_defect R).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (Twist.defect_nonneg R y)]
  exact hs hy

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
