module

public import JSPPenrose.SmoothChartMotion
public import JSPPenrose.ManifoldParameterVelocity

/-!
Finite composition of compact coordinate motions. The common parameter
interval, global smoothness, support, closed embeddings and differential
injectivity are retained. Initial velocities add pointwise.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

structure CompactChartMotion (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  chart : SmoothCoordinateChart M
  vector : SpatialPoint → SpatialPoint
  vector_smooth : ContDiff ℝ ∞ vector
  vector_compact : HasCompactSupport vector
  support_target : tsupport vector ⊆ chart.chart.target

namespace CompactChartMotion

variable (motion : CompactChartMotion M)

def map (parameter : ℝ) : M → M := motion.chart.compactVectorMotion motion.vector parameter

def motionSet : Set M := motion.chart.chart.symm '' tsupport motion.vector

theorem motionSet_compact : IsCompact motion.motionSet :=
  motion.vector_compact.image_of_continuousOn
    (motion.chart.chart.continuousOn_symm.mono motion.support_target)

def velocity (point : M) : SpatialTangent point :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter : ℝ => motion.map parameter point) 0 1

theorem map_zero (point : M) : motion.map 0 point = point :=
  motion.chart.compactVectorMotion_zero motion.vector point

theorem map_eq_self_off (parameter : ℝ) {point : M} (hpoint : point ∉ motion.motionSet) :
    motion.map parameter point = point :=
  motion.chart.compactVectorMotion_eq_self_off motion.vector parameter hpoint

def radius : ℝ := Classical.choose
  (motion.chart.exists_compactVectorMotion_interval motion.vector motion.vector_smooth
    motion.vector_compact motion.support_target)

theorem radius_pos : 0 < motion.radius :=
  (Classical.choose_spec (motion.chart.exists_compactVectorMotion_interval
    motion.vector motion.vector_smooth motion.vector_compact motion.support_target)).1

theorem joint_smooth :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => motion.map pair.1 pair.2)
      (Ioo (-motion.radius) motion.radius ×ˢ univ) :=
  (Classical.choose_spec (motion.chart.exists_compactVectorMotion_interval
    motion.vector motion.vector_smooth motion.vector_compact motion.support_target)).2.1

theorem map_regular {parameter : ℝ} (hparameter : |parameter| < motion.radius) :
    Topology.IsClosedEmbedding (motion.map parameter) ∧
      ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (motion.map parameter) point) :=
  (Classical.choose_spec (motion.chart.exists_compactVectorMotion_interval
    motion.vector motion.vector_smooth motion.vector_compact motion.support_target)).2.2 parameter hparameter

theorem initial_velocity (point : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter : ℝ => motion.map parameter point) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (motion.velocity point)) := by
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞
      (fun parameter : ℝ => motion.map parameter point) 0 := by
    have hjoint := (motion.joint_smooth (0, point)
      ⟨⟨neg_lt_zero.mpr motion.radius_pos, motion.radius_pos⟩, mem_univ point⟩).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨neg_lt_zero.mpr motion.radius_pos, motion.radius_pos⟩, mem_univ point⟩)
    exact hjoint.comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  apply (hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  change mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter : ℝ => motion.map parameter point) 0 scalar =
    scalar • motion.velocity point
  conv_lhs => rw [show scalar = scalar • (1 : ℝ) by simp, map_smul]
  rfl

end CompactChartMotion

namespace FiniteChartMotion

def map : List (CompactChartMotion M) → ℝ → M → M
  | [], _ => id
  | first :: rest, parameter => first.map parameter ∘ map rest parameter

def radius : List (CompactChartMotion M) → ℝ
  | [] => 1
  | first :: rest => min first.radius (radius rest)

def motionSet : List (CompactChartMotion M) → Set M
  | [] => ∅
  | first :: rest => first.motionSet ∪ motionSet rest

def velocity : List (CompactChartMotion M) → SpatialVectorField M
  | [] => fun _ => 0
  | first :: rest => fun point => first.velocity point + velocity rest point

theorem radius_pos (motions : List (CompactChartMotion M)) : 0 < radius motions := by
  induction motions with
  | nil => exact zero_lt_one
  | cons first rest ih => exact lt_min first.radius_pos ih

theorem motionSet_compact (motions : List (CompactChartMotion M)) : IsCompact (motionSet motions) := by
  induction motions with
  | nil => exact isCompact_empty
  | cons first rest ih => exact first.motionSet_compact.union ih

theorem map_zero (motions : List (CompactChartMotion M)) (point : M) : map motions 0 point = point := by
  induction motions with
  | nil => rfl
  | cons first rest ih => change first.map 0 (map rest 0 point) = point; rw [ih, first.map_zero]

theorem map_eq_self_off (motions : List (CompactChartMotion M)) (parameter : ℝ)
    {point : M} (hpoint : point ∉ motionSet motions) : map motions parameter point = point := by
  induction motions with
  | nil => rfl
  | cons first rest ih =>
    change first.map parameter (map rest parameter point) = point
    rw [ih (fun h => hpoint (Or.inr h)), first.map_eq_self_off parameter (fun h => hpoint (Or.inl h))]

theorem joint_smooth (motions : List (CompactChartMotion M)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => map motions pair.1 pair.2)
      (Ioo (-radius motions) (radius motions) ×ˢ univ) := by
  induction motions with
  | nil => exact contMDiffOn_snd
  | cons first rest ih =>
    have hrest := ih.mono (fun (pair : ℝ × M)
        (hpair : pair ∈ Ioo (-radius (first :: rest)) (radius (first :: rest)) ×ˢ univ) =>
      ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hpair.1.1,
          hpair.1.2.trans_le (min_le_right _ _)⟩, mem_univ pair.2⟩)
    exact first.joint_smooth.comp (contMDiffOn_fst.prodMk hrest)
      (fun pair hpair =>
        ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hpair.1.1,
            hpair.1.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)

theorem map_regular (motions : List (CompactChartMotion M)) {parameter : ℝ}
    (hparameter : |parameter| < radius motions) :
    Topology.IsClosedEmbedding (map motions parameter) ∧
      ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (map motions parameter) point) := by
  induction motions with
  | nil => exact ⟨Topology.IsClosedEmbedding.id, fun _ => by rw [map, mfderiv_id]; exact Function.injective_id⟩
  | cons first rest ih =>
    have hfirst := first.map_regular (hparameter.trans_le (min_le_left _ _))
    have hrest := ih (hparameter.trans_le (min_le_right _ _))
    refine ⟨hfirst.1.comp hrest.1, ?_⟩
    intro point
    change Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (first.map parameter ∘ map rest parameter) point)
    rw [mfderiv_comp point (mdifferentiableAt_of_mfderiv_injective (hfirst.2 _))
      (mdifferentiableAt_of_mfderiv_injective (hrest.2 point))]
    exact (hfirst.2 _).comp (hrest.2 point)

theorem initial_velocity (motions : List (CompactChartMotion M)) (point : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter : ℝ => map motions parameter point) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (velocity motions point)) := by
  induction motions with
  | nil => simpa +instances only [map, velocity, id_eq, ContinuousLinearMap.smulRight_zero] using!
      hasMFDerivAt_const point (0 : ℝ)
  | cons first rest ih =>
    have hjoint := (first.joint_smooth (0, point)
      ⟨⟨neg_lt_zero.mpr first.radius_pos, first.radius_pos⟩, mem_univ point⟩).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨neg_lt_zero.mpr first.radius_pos, first.radius_pos⟩, mem_univ point⟩)
    exact hasMFDerivAt_parameter_curve_of_identity_slice
      (fun pair => first.map pair.1 pair.2) first.map_zero point
      (hjoint.mdifferentiableAt (by simp)) (first.velocity point) (first.initial_velocity point)
      (fun parameter => map rest parameter point) (map_zero rest point) (velocity rest point) ih

end FiniteChartMotion

end

end JSPPenrose
