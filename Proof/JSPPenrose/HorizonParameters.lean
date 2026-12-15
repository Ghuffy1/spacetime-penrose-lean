import JSPPenrose.KruskalMetric

/-! A boundary defining function equal to the lapse or its square, dividing one null coordinate. -/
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
variable (F : Static.Isotropic.Realization S C)

def level (sq : Bool) (t : ℝ) := if sq then t^2 else t

structure Parameter (D : Patch S) (F : Static.Isotropic.Realization S C) where
  sq : Bool
  T : SpatialPoint → ℝ
  zero : T D.p = 0
  interior : ∀ᶠ y in 𝓝 D.p, 0 < T y ↔ 0 < D.A.t y
  agrees : D.Extends (fun x => level sq (P.L x)) T
  q : SpatialPoint → ℝ × ℝ
  nulls : D.Extends (nullPair F) q
  B : SpatialPoint → ℝ
  smooth : ContDiffAt ℝ ∞ B D.p
  left : Bool
  factor : ∀ᶠ y in 𝓝 D.p, (if left then (q y).1 else (q y).2) = T y * B y

lemma factor_regular {n : ℝ} (hn : n < 1) : ContDiffAt ℝ ∞ horizonFactor n := by
  have hp := sub_pos.mpr hn
  unfold horizonFactor
  fun_prop (disch := first | positivity | assumption)

lemma parameter_regular (h : P.Calibrated m) (hr : D.RegularBranch m future) :
    Nonempty (Parameter D F) := by
  obtain ⟨b,hb,hb'⟩ := (regular_extension F h hr).2
  let q := fun y => regularBranch future m (D.N y) (b y)
  have hz := (hr.horizon.self_of_nhds D.face).1
  have hv : D.N D.p < 1 := hz.trans_lt zero_lt_one
  have he : D.Extends (nullPair F) q := by
    constructor
    · unfold SmoothNear
      filter_upwards [hb,D.regular_N,D.regular_N.self_of_nhds.continuousAt.eventually
        (gt_mem_nhds hv)] with y hy hn hv'
      exact (regular_branch_smooth future m (D.N y,b y) hv').comp y (hn.prodMk hy)
    · filter_upwards [hb',D.on_side] with y hy hj
      intro ht
      unfold q
      rw [hy ht,(hj ht).2.1,nullPair,F.kruskal_remainder h.mass future]
  let B := fun y => if future then -(horizonFactor (D.N y)*Real.exp (-kappa m*b y))
    else horizonFactor (D.N y)*Real.exp (kappa m*b y)
  refine ⟨⟨true,D.N,hz,norm_signs hr,⟨D.regular_N,
    D.on_side.mono fun _ hy ht => (hy ht).2.1⟩,q,he,B,?_,future,?_⟩⟩
  · have hf := (factor_regular hv).comp D.p D.regular_N.self_of_nhds
    have hj := hb.self_of_nhds
    cases future <;> simp only [B,Bool.false_eq_true,↓reduceIte]
    · exact hf.mul (contDiffAt_const.mul hj).exp
    · exact (hf.mul ((contDiffAt_const (c := -kappa m)).mul hj).exp).neg
  exact Eventually.of_forall fun y => by
    cases future <;> simp [B,q,regularBranch,mul_comm]

lemma parameter_bifurcate (h : P.Calibrated m) (hr : D.Bifurcate) :
    Nonempty (Parameter D F) := by
  obtain ⟨b,hb,hb'⟩ := (bifurcate_extension F h hr).2
  obtain ⟨a,Y,hf⟩ := factors hr
  have hz : D.root a Y D.p = 0 := by simp [root,D.face]
  have hv : (D.root a Y D.p)^2 < 1 := by rw [hz]; norm_num
  have hs := smooth_root hf
  let q := fun y => bifurcation m (D.root a Y y) (b y)
  have he : D.Extends (nullPair F) q := by
    constructor
    · unfold SmoothNear
      filter_upwards [hb,hs,(hs.self_of_nhds.continuousAt.pow 2).eventually (gt_mem_nhds hv)]
        with y hy hn hv'
      exact (bifurcation_smooth m (D.root a Y y,b y) hv').comp y (hn.prodMk hy)
    · filter_upwards [hb',pull_root hf] with y hy hj
      intro ht
      unfold q
      rw [hy ht,hj ht,nullPair,Static.s,
        bifurcation_extends_kruskal h.mass (P.positive _) (P.bounds _).2]
  let B := fun y => -(horizonFactor (D.root a Y y ^ 2)*Real.exp (-kappa m*b y))
  refine ⟨⟨false,D.root a Y,hz,root_side hf,⟨hs,pull_root hf⟩,q,he,B,?_,true,?_⟩⟩
  · have hu := (factor_regular hv).comp D.p (hs.self_of_nhds.pow 2)
    exact (hu.mul ((contDiffAt_const (c := -kappa m)).mul hb.self_of_nhds).exp).neg
  exact Eventually.of_forall fun y => by simp [B,q,bifurcation,mul_comm]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
