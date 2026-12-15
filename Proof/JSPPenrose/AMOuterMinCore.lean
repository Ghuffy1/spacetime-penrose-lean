import JSPPenrose.AMOuterMinSelect
import JSPPenrose.AMOuterMinSmall

/-! Steep approximate minimal sheets with binary fidelity on the inner open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Chart

def unitForce (a : M → ℝ) (x : M) := 1-2*a x

theorem unitForce_smooth (ha : SmoothUnit a) : C∞ (unitForce a) :=
  contMDiff_const.sub (contMDiff_const.mul ha.1)

theorem unitForce_le (ha : SmoothUnit a) (p : M) : |unitForce a p| ≤ 1 := by
  rw [unitForce,abs_le]
  constructor <;> linarith [(ha.2 p).1,(ha.2 p).2]

def baseData (D : SmoothInitialData M) (ha : SmoothUnit a) :=
  forced D (unitForce_smooth ha)

def coreData (D : SmoothInitialData M) (ha : SmoothUnit a) (δ : ℝ) :=
  (baseData D ha).affineSecondFundamental δ 0

theorem coreData_jang (D : SmoothInitialData M) (ha : SmoothUnit a) (δ : ℝ)
    (u : M → ℝ) (p : M) :
    (coreData D ha δ).jangTensorTrace (coreData D ha δ).secondFundamentalForm u p =
      (2+1/D.jangWeight u p ^ 2)*(δ*unitForce a p) := by
  have hh := forced_jang D (unitForce_smooth ha) u p
  change (baseData D ha).jangTensorTrace (baseData D ha).secondFundamentalForm u p =
    (2+1/(baseData D ha).jangWeight u p ^ 2)*unitForce a p at hh
  change _ = (2+1/(baseData D ha).jangWeight u p ^ 2)*(δ*unitForce a p)
  rw [coreData,jangTensorTrace,affineSecondFundamental_trace]
  rw [jangTensorTrace] at hh
  set D' := baseData D ha
  change δ * _ + 3*0 - (δ*D'.secondFundamentalForm p (D'.gradient u p) (D'.gradient u p) +
    0*D'.metric.inner p (D'.gradient u p) (D'.gradient u p))/D'.jangWeight u p^2 = _
  rw [zero_mul,add_zero,mul_zero,add_zero,mul_div_assoc,← mul_sub,hh]
  ring

theorem coreData_equation (D : SmoothInitialData M) (ha : SmoothUnit a) (δ : ℝ) :
    (coreData D ha δ).regularizedJang (coreData D ha δ).secondFundamentalForm m u p +
      ν * (coreData D ha δ).laplacian u p = 0 ↔
    Equation D (fun x => δ*unitForce a x) u m ν p := by
  rw [regularizedJang,coreData_jang,Equation]
  change D.jangMeanCurvature u p - (2+1/D.jangWeight u p ^ 2)*(δ*unitForce a p) -
    m*u p + ν*D.laplacian u p = 0 ↔ _
  constructor <;> intro h <;> linarith

theorem forced_level (D : SmoothInitialData M) (hF : C∞ F)
    (hr : mvfderiv (I:=𝓡∂ 3) u p ≠ 0) :
    (forced D hF).levelTensorTrace u p = 2 * F p := by
  rw [forced,Gradient.shifted_level _ _ hr,Gradient.affine_level D hr]
  ring

variable {z R : ℝ} {n : ℕ}

structure Approximation (D : SmoothInitialData M) (E K : Set M) (a u : M → ℝ)
    (δ ν m z α R ε : ℝ) (n : ℕ) : Prop where
  unit : SmoothUnit a
  perturb : δ ∈ Icc (0:ℝ) ε
  smooth : C∞ u
  cap : 0 < m
  visc : 0 < ν
  scale : 0 < α
  small : m ≤ ε
  thin : α ≤ ε
  center : |α*z| ≤ ε
  visc5 : ν ≤ m^5
  high : ∀ p ∈ K, ν * D.jangWeight u p ^ n ≤ ε
  visc3 : ∀ p ∈ K, ν * D.jangWeight u p ^ 3 ≤ 1/4
  steep : Steep D u K R z
  close : ∀ v : ℝ, |v-z| ≤ 4 → |m*v| ≤ ε
  equation : ∀ p ∈ interior K, Equation D (fun x => δ * unitForce a x) u m ν p
  expansion : ∀ p ∈ interior K, |u p-z| ≤ 4 → |D.levelMeanCurvature u p| ≤ 4*ε
  error : errorL1 D E K (ramp α ∘ u) ≤ ε

theorem expansion_le (hF : C∞ F)
    (h : Selection (forced D hF) S u ν m z α R ε n) (hp : p ∈ S)
    (hv : |u p-z| ≤ 4) (hf : |F p| ≤ ε) :
    |D.levelMeanCurvature u p| ≤ 4*ε := by
  have h₁ := h.strip.expansion p hp hv
  rw [forced_level D hF (h.strip.reg p hp hv)] at h₁
  change |D.levelMeanCurvature u p - 2*F p - m*u p| ≤ ε at h₁
  have h₂ := h.strip.close (u p) hv
  simp only [sub_zero,abs_le] at h₁ h₂ hf ⊢
  constructor <;> linarith

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
