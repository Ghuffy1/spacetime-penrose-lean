import JSPPenrose.NullRest
import JSPPenrose.AMOuterCoframePrimitive
import JSPPenrose.BrayNullDevelop

/-! The mass zero data give an entire spacelike graph in Minkowski space, with both tensors on the original manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}


namespace Minkowski
open Twist SmoothFlow
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "V" => ℝ × SpatialPoint
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

def lorentz (v w : V) : ℝ := ⟪v.2,w.2⟫ - v.1 * w.1

/-- A proper spacelike embedding with the given first and second fundamental forms
in mass zero Schwarzschild spacetime, with its flat extension across the spatial origin. -/
structure Realizes (d : SmoothInitialData X) (A : X → V) : Prop where
  proper : IsProperMap A
  embedding : Topology.IsClosedEmbedding A
  regular : ContMDiff (𝓡∂ 3) 𝓘(ℝ,V) ∞ A
  immersion : ∀ x, Function.Injective (δ A x)
  induced : ∀ x (v w : SpatialTangent x), d.metric.inner x v w = lorentz (δ A x v) (δ A x w)
  normal : ∃ N : X → V, ContMDiff (𝓡∂ 3) 𝓘(ℝ,V) ∞ N ∧
    (∀ x, 0 < (N x).1) ∧ (∀ x, lorentz (N x) (N x) = -1) ∧
    (∀ x (v : SpatialTangent x), lorentz (N x) (δ A x v) = 0) ∧
    (∀ x (v w : SpatialTangent x),
      d.secondFundamentalForm x v w = lorentz (δ N x v) (δ A x w))

omit [ConnectedSpace X] [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma pair {t : X → ℝ} {p : X → E} (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ t)
    (hp : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E) ∞ p) {x : X} (v : SpatialTangent x) :
    δ (fun z => (t z,p z)) x v = (δ t x v,δ p x v) := by
  let A := fun z => (t z,p z)
  have ha := (ht.prodMk_space hp).mdifferentiable (by simp) x
  have pr (G : V →L[ℝ] ℝ) : δ (G ∘ A) x v = G (δ A x v) := by
    rw [mvfderiv_comp_apply x (G.differentiableAt.mdifferentiableAt) ha,mvfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  apply Prod.ext
  · exact (pr (ContinuousLinearMap.fst ℝ ℝ E)).symm
  let G := ContinuousLinearMap.snd ℝ ℝ E
  have hs : δ (G ∘ A) x v = G (δ A x v) := by
    rw [mvfderiv_comp_apply x (G.differentiableAt.mdifferentiableAt) ha,mvfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  exact hs.symm

theorem realize (S : NullEnd.EmptyData d e) (hm : q.mass = 0) : ∃ A, Realizes d A := by
  obtain ⟨F⟩ := S.frame hm
  obtain ⟨p,hp⟩ := global_coordinates (show Twist.End e d from ⟨S.decay,S.core⟩)
    S.all_interior (F.closed S.decay)
  obtain ⟨t,ht,hd⟩ := F.primitive p
  let A := fun z => (t z,p z)
  have hr : ContMDiff (𝓡∂ 3) 𝓘(ℝ,V) ∞ A := ht.prodMk_space p.contMDiff
  have hi : Function.LeftInverse (p.symm ∘ Prod.snd) A := fun x => p.symm_apply_apply x
  have he := hi.isClosedEmbedding (p.symm.continuous.comp continuous_snd) hr.continuous
  have ha (x : X) (v : SpatialTangent x) :
      δ A x v = (F.beta x v,F.alpha x v) := by
    rw [show A = fun z => (t z,p z) from rfl,pair ht p.contMDiff,hd]
    exact congrArg (fun h => (F.beta x v,h v)) (show δ p x = F.alpha x from hp x)
  refine ⟨A,he.isProperMap,he,hr,?_,?_,?_⟩
  · intro x v w hv
    rw [ha,ha] at hv
    exact (F.invertible x).injective (congrArg Prod.snd hv)
  · intro x v w
    rw [ha,ha]
    exact F.metric v w
  refine ⟨fun x => (F.time.u x,F.normal x),F.time.lapse.prodMk_space F.normal_smooth,F.positive,
    F.normal_unit,?_,?_⟩
  · intro x v
    rw [ha]
    exact F.normal_orthogonal v
  intro x v w
  rw [ha,pair F.time.lapse F.normal_smooth]
  exact F.curvature v w

end Minkowski

end JSPPenrose.FixedProfileJet.ExhaustionData
