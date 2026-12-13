import OAI.Algebra.Finitistic.Bimodule.BimoduleBarResolution
import OAI.Algebra.Finitistic.Tensor.BalancedProjectiveLeft
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

abbrev bimoduleStalk (X : ModuleCat.{u} (Enveloping k B)) : BiComplex k B :=
  (HomologicalComplex.single (ModuleCat (Enveloping k B)) (.up ℤ) 0).obj X

/-- 实际的有界右投射解消数据，包括双模
增广及其拟同构性，未假设张量积比较结论。 -/
structure AugmentedProjective (P : BiComplex k B) (X : ModuleCat.{u} (Enveloping k B)) where
  data : BoundedProjective k B P
  augmentation : P ⟶ bimoduleStalk k B X
  quasiIso : QuasiIso augmentation

namespace AugmentedProjective
variable {k B} {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)

/-- 增广诱导出具体的有限总复形之间的变换。 -/
def tensorAugmentation : functor k B P res.data.degrees
    (intervalDegrees_strictMono res.data.lower res.data.upper) ⟶
    functor k B (bimoduleStalk k B X) res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) :=
  leftTensorNat res.data.degrees (intervalDegrees_strictMono res.data.lower res.data.upper)
    res.augmentation

/-- 当输入为投射左模时，每一行的水平增广都是 B-线性拟同构，
这适用于 bar 总复形的每一项。 -/
theorem projectiveRow_quasiIso (N : ModuleCat.{u} B) [Projective N] :
    QuasiIso (((BimoduleBalancedTensor.functor k B
      (BalancedTensor.ScalarLeftModule k B N)).mapHomologicalComplex (.up ℤ)).map
        res.augmentation) := by
  let : Module.Projective B (BalancedTensor.ScalarLeftModule k B N) :=
    inferInstanceAs (Module.Projective B N)
  let := res.quasiIso
  exact BimoduleBalancedTensor.projectiveInput_quasiIso k B _ res.augmentation

/-- 特别地，DerivedBar 给出的实际解消具备后续证明有限总复形
拟同构所需的全部投射行。 -/
theorem barRow_quasiIso (Z : ChainComplex (ModuleCat.{u} B) ℕ) (n : ℕ) :
    QuasiIso (((BimoduleBalancedTensor.functor k B
      (BalancedTensor.ScalarLeftModule k B ((DerivedBar.barTotal k B Z).X n))).mapHomologicalComplex
        (.up ℤ)).map res.augmentation) := by
  let : Projective ((DerivedBar.barTotal k B Z).X n) := DerivedBar.barTotal_projective k B Z n
  exact projectiveRow_quasiIso res _
end AugmentedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
