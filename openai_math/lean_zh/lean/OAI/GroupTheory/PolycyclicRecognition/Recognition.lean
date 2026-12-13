import OAI.GroupTheory.PolycyclicRecognition.GromovImport
import OAI.GroupTheory.PolycyclicRecognition.RecognitionFromGromov
import OAI.GroupTheory.PolycyclicRecognition.ConditionalBoundedHeight
import OAI.GroupTheory.PolycyclicRecognition.CoarseFiniteGeneration
import OAI.GroupTheory.PolycyclicRecognition.FiniteCovolumeLattice
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 虚多循环群的无条件拟等距识别

将几何高度定理、关于有限性与对偶性的最后论证以及可解群的
格实现同 Gromov 的多项式增长定理结合起来，可得
虚多循环性以及有限指数子群的一致格模型。
-/

noncomputable section
namespace PolycyclicRecognition

open Module LieAlgebra MeasureTheory
open scoped Manifold NNReal

/-- 群的识别主定理及其一致格实现。 -/
theorem group_recognition
    {P J : Type} [Group P] [Group J] [Group.FG P] [Group.FG J]
    (e : GroupCoarseEquivalence P J) (hP : IsVirtuallyPolycyclic P) :
    IsVirtuallyPolycyclic J ∧
      ∃ Γ : Subgroup J, Γ.FiniteIndex ∧
        ∃ (S : SimplyConnectedSolvableLieModel) (Λ : Subgroup S.carrier),
          IsUniformLattice Λ ∧ Nonempty (Γ ≃* Λ) :=
  group_recognition_of_gromov (fun _ => gromovPolynomialGrowthInput) e hP

/-- 与可解李群中的一致格拟等距的群，虚同构于
某个连通且单连通的可解李群中的一致格。
新的环境李群可以与原来的李群不同。 -/
theorem uniform_lattice_recognition
    (S : SimplyConnectedSolvableLieModel) (Λ : Subgroup S.carrier)
    (hΛ : IsUniformLattice Λ)
    {J : Type} [Group J] [Group.FG J] (e : GroupCoarseEquivalence Λ J) :
    ∃ Γ : Subgroup J, Γ.FiniteIndex ∧
      ∃ (R : SimplyConnectedSolvableLieModel) (Δ : Subgroup R.carrier),
        IsUniformLattice Δ ∧ Nonempty (Γ ≃* Δ) :=
  uniform_lattice_recognition_of_gromov (fun _ => gromovPolynomialGrowthInput) S Λ hΛ e

/-- 定理的度量形式，保留了闭球紧的字度量的具体数据。 -/
theorem recognition_and_lattice
    {P J : Type} [Group P] [Group J] [MetricSpace P] [MetricSpace J]
    [IsIsometricSMul P P] [IsIsometricSMul J J] [Group.FG P] [Group.FG J]
    [DiscreteTopology J] [ProperSpace J]
    [MeasurableSpace J] [BorelSpace J] [MeasurableMul J]
    (e : MetricQuasiEquivalence P J) (hP : IsVirtuallyPolycyclic P)
    (CP : LinearMetricChains P)
    (hPfinite : ∀ r : ℝ, (Metric.closedBall (1 : P) r).Finite) :
    IsVirtuallyPolycyclic J ∧
      ∃ Γ : Subgroup J, Γ.FiniteIndex ∧
        ∃ (S : SimplyConnectedSolvableLieModel) (Λ : Subgroup S.carrier),
          IsUniformLattice Λ ∧ Nonempty (Γ ≃* Λ) :=
  recognition_and_lattice_of_gromov (fun _ => gromovPolynomialGrowthInput) e hP CP hPfinite

/-- 关于有限余体积格的完整推论。由给定的粗等价可知源格
有限生成，随后用已有的离散子群定理即可推出
它是多循环群，无需假设该格为一致格。 -/
theorem lattice_recognition
    (S : SimplyConnectedSolvableLieModel) (Λ : Subgroup S.carrier)
    (hΛ : IsFiniteCovolumeLattice Λ)
    {J : Type} [Group J] [Group.FG J] (e : GroupCoarseEquivalence Λ J) :
    ∃ Γ : Subgroup J, Γ.FiniteIndex ∧
      ∃ (R : SimplyConnectedSolvableLieModel) (Δ : Subgroup R.carrier),
        IsUniformLattice Δ ∧ Nonempty (Γ ≃* Δ) := by
  obtain ⟨d⟩ := S.nonempty_properChainMetric geodesicMetricExistenceInput
  let := d.compatibleMetric
  let : Group.FG Λ := e.symm.finitelyGenerated
  let : DiscreteTopology Λ := hΛ.1
  have hpoly : IsPolycyclic Λ :=
    isPolycyclic_finitelyGenerated_discrete_solvableLieGroup
      (E := S.modelSpace) Λ
  exact (group_recognition e hpoly.isVirtuallyPolycyclic).2

/-- 论文中独立表述的几何主定理。 -/
theorem main_uniform_bounded_height
    (R : SimplyConnectedSolvableLieModel) (d : ProperChainMetric R.carrier)
    {a : ℕ} (T : TriangularAdjoint (GroupLieAlgebra (𝓘(ℝ, R.modelSpace)) R.carrier) a)
    (huni : ModelIsUnimodular R)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (q : HeightSpace T.character ≃ₗ[ℝ] W)
    (Exp : GroupLieAlgebra (𝓘(ℝ, R.modelSpace)) R.carrier → R.carrier)
    (hExp : IsGroupExponential Exp) (π : R.carrier →* Multiplicative W)
    (hπExp : ∀ x, (π (Exp x)).toAdd = q (heightProjection T.character x)) :
    letI := d.compatibleMetric
    ∃ A : Subgroup (W ≃ₗ[ℝ] W), Set.Finite (A : Set (W ≃ₗ[ℝ] W)) ∧
      ∀ K C : ℝ, 1 ≤ K → 0 ≤ C → ∃ B : ℝ, 0 ≤ B ∧
        ∀ F : SelfQuasiIsometry R.carrier K C, ∃ AF : A, ∀ g,
          ‖(π (F.toFun g)).toAdd - ((π (F.toFun 1)).toAdd + AF.val (π g).toAdd)‖ ≤ B :=
  uniform_bounded_height R d T huni q Exp hExp π hπExp

end PolycyclicRecognition

end

end OAI
