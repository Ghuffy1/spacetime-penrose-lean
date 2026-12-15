import JSPPenrose.HorizonConnectivity

/-! Isotropic coordinates give connected interior shells for all sufficiently small values of the squared lapse. -/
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



variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}
open Filter Topology RestCorrection

namespace Static
theorem small_radius (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    ∃ r > m/2, (recovered m r)^2 < a := by
  have hc : ContinuousAt (fun r => (recovered m r)^2) (m/2) := by
    unfold recovered
    fun_prop (disch := linarith)
  have h₀ : (recovered m (m/2))^2 < a := by
    rw [recovered,show 2*(m/2)-m=0 by ring,zero_div,zero_pow (by decide : 2 ≠ 0)]
    exact ha
  have hn : ∀ᶠ r in 𝓝[>] (m/2), m/2 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hn.and
    (hc.continuousWithinAt (s := Ioi (m/2)) |>.eventually (gt_mem_nhds h₀))).exists
  exact ⟨r,hr,h⟩

theorem Isotropic.shell_connected (C : P.Isotropic m) (hm : 0 < m) {r : ℝ} (hr : m/2 < r) :
    IsPreconnected {y | P.radius m y < r} := by
  let c := C.chart.chart
  have hs : shell (m/2) r ⊆ c.target := by
    rw [show c.target = _ from C.target]
    exact fun _ hz => hz.1
  have he : c.symm '' shell (m/2) r = {y | P.radius m y < r} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change P.radius m (c.symm z) < r
      rw [← C.radial,c.right_inv (hs hz)]
      exact hz.2
    · intro hy
      have hy' : y ∈ c.source := C.source.symm ▸ mem_univ _
      refine ⟨c y,?_,c.left_inv hy'⟩
      change m/2 < ‖C.chart.chart y‖ ∧ ‖C.chart.chart y‖ < r
      rw [C.radial]
      exact ⟨P.half_lt_radius hm y,hy⟩
  rw [← he]
  exact (connected_shell (by positivity) hr).isPreconnected.image _ (c.continuousOn_invFun.mono hs)

end Static

namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

theorem shell_image {r : ℝ} (hr : m/2 < r) :
    i '' {y | P.radius m y < r} = Set.range i ∩ {x | R.N x < (Static.recovered m r)^2} := by
  have hh (y : M) : P.radius m y < r ↔ R.N (i y) < (Static.recovered m r)^2 := by
    rw [B.toRestriction.norm,Static.s,sq_lt_sq₀ (P.positive y).le
      (Static.recovered_bounds B.mass hr).1.le]
    exact lt_iff_lt_of_le_iff_le (P.radius_order B.mass hr y).1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨mem_range_self y,(hh y).mp hy⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact ⟨y,(hh y).mpr hy,rfl⟩

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
