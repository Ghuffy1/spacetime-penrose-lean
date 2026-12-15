import JSPPenrose.TwistChart

/-! Coordinate expressions for the signed normal current on the positive side of a horizon. -/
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

def normalCurrent (R : Potentials d) (x : X) :=
  mvfderiv (I := 𝓡∂ 3) R.N x (current R x)

def projectedTerm (D : Patch S) (z : SpatialPoint) :=
  D.N z * D.field z (D.proj D.N z) -
    D.u z ^ 2 * D.G z (D.proj D.N z) (D.proj D.N z)

def directTerm (D : Patch S) (z : SpatialPoint) :=
  D.N z * D.field z (D.normalGrad z) -
    D.u z ^ 2 * fderiv ℝ D.N z (D.normalGrad z) + (fderiv ℝ D.N z (D.X z)) ^ 2

lemma side_current (D : Patch S) (O : Restriction S R i) (H : Equations R) :
    ∀ᶠ y in 𝓝[D.side] D.p, R.N (i (D.j y)) = D.N y ∧
      2 * D.u y * normalCurrent R (i (D.j y)) = D.projectedTerm y ∧
      2 * D.u y * normalCurrent R (i (D.j y)) = D.directTerm y := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [D.on_side,eventually_eventually_nhds.mpr D.on_side,field_force (D := D)]
    with y hj he hf ht
  change 0 < D.A.t y at ht
  obtain ⟨hz,hN,hi⟩ := hj ht
  have hn : D.N =ᶠ[𝓝 y] P.s ∘ D.j := by
    filter_upwards [he,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hh hz'
    exact (hh hz').2.1
  have nh := (O.norm (D.j y)).trans hN.symm
  have uh := hz.2.2.1.trans (O.lapse (D.j y))
  refine ⟨nh,?_,?_⟩
  · have hv := D.along hz hi (P.s_smooth _) hn
    have hu : 0 < R.u (i (D.j y)) := by rw [← O.lapse]; exact S.positive _
    rw [projectedTerm,hf ht,uh,O.force,hz.2.2.2.2,O.first,← nh]
    exact H.projected_contraction hu (projected_pull O hv)
  rw [directTerm,hf ht,uh,O.force,pulled_deriv hz (P.s_smooth _) hn,
    pulled_deriv hz (P.s_smooth _) hn,normalGrad_push hz hi hn,hz.2.2.2.1,
    O.dN,O.dN,O.shift,O.gradient,← nh]
  exact H.normal_contraction _

def Controlled (D : Patch S) (R : Potentials d) (i : M → X) :=
  ∃ f : SpatialPoint → ℝ, ContinuousAt f D.p ∧
    ∀ᶠ z in 𝓝[D.side] D.p, normalCurrent R (i (D.j z)) = D.N z ^ 2 * f z

theorem regular_current (h : D.RegularBranch m future)
    (O : Restriction S R i) (H : Equations R) : D.Controlled R i := by
  obtain ⟨V,hV,he⟩ := regular_direction h
  let f (z : SpatialPoint) := (D.field z (V z) - D.u z ^ 2 * D.G z (V z) (V z)) / (2 * D.u z)
  have hc := hV.self_of_nhds.continuousAt
  have hu := D.u_reg.self_of_nhds
  have h2 : ContinuousAt (fun y => 2 * D.u y) D.p := continuousAt_const.mul hu.continuousAt
  have hs : ContinuousAt (fun y => D.field y (V y)) D.p := by
    exact (h2.mul ((hu.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply hc)).sub
      (strain_cont D.X_reg.self_of_nhds.continuousAt hc)
  refine ⟨f,(hs.sub ((hu.continuousAt.pow 2).mul
    ((D.g_reg.self_of_nhds.continuousAt.clm_apply hc).clm_apply hc))).div h2
    (mul_ne_zero two_ne_zero h.positive.ne'),?_⟩
  filter_upwards [D.side_current O H,he.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne h.positive.ne').filter_mono nhdsWithin_le_nhds]
    with y hy hj hp
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp)
  rw [hy.2.1,projectedTerm,hj]
  simp only [f,field,strain,map_smul,smul_apply,smul_eq_mul]
  field_simp

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
