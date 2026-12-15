import JSPPenrose.EndOriginalFilter
import JSPPenrose.EndConformalLimit

/-! An original Schwarzschild realization from first-order end limits and signed horizon data. -/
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

namespace Static

lemma sigma_space (P : Static M) : SigmaCompactSpace M := by
  let a (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hp (n) : 0 < a n := by unfold a; positivity
  refine ⟨fun n => P.s ⁻¹' Icc (a n) (1-a n),fun n =>
    P.slabs (a n) (1-a n) (hp n) (sub_lt_self _ (hp n)),eq_univ_of_forall ?_⟩
  intro x
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,h1,h2⟩ := ((ht.eventually_lt_const (P.bounds x).1).and
    (ht.eventually_lt_const (P.d_pos x))).exists
  apply mem_iUnion.mpr
  exact ⟨n,h1.le,le_sub_comm.mpr h2.le⟩

namespace EndData
variable {l : Filter M} (E : EndData P m l)

lemma first_radius (hm : 0 < m) :
    Tendsto (fun x => P.radius m x • fderiv ℝ (form E.c P.flat) (E.c.chart x)) l (𝓝 0) := by
  have ht := ((E.ratio hm).inv₀ one_ne_zero).smul E.scaled_form
  have hz : (1 : ℝ)⁻¹ • (0 : Develop.Triple SpatialPoint) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,zero_apply,smul_zero]
  rw [hz] at ht
  apply ht.congr'
  filter_upwards [E.positive] with x hx
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,smul_apply,smul_apply,smul_smul,inv_div,div_mul_cancel₀ _ hx.ne']

def atEnd [SigmaCompactSpace M] (h : P.Calibrated m)
    (he : comap (P.radius m) atTop ≤ l) : (cone P h).EuclideanEnd where
  chart := E.c
  covers := E.covers.filter_mono he
  radius := (E.ratio h.mass).mono_left he
  metric := E.flat_metric.mono_left he
  first := (E.first_radius h.mass).mono_left he

end EndData
end Static

namespace PositiveRegion
variable {R : Potentials d} (B : PositiveRegion S R i m)
  (E : Static.EndData P m (comap i (cocompact X)))
  [PreconnectedSpace X] [NoncompactSpace X]

include B E in
theorem end_rigidity : ∃ A, Patch.Realizes d m A := by
  obtain ⟨x,y,_⟩ := B.at_infinity.exists
  have : Nonempty M := ⟨y⟩
  have : SigmaCompactSpace M := P.sigma_space
  have hl := E.energy B.mass
  exact B.rigidity hl (E.atEnd (B.calibrate hl) B.escape)

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
