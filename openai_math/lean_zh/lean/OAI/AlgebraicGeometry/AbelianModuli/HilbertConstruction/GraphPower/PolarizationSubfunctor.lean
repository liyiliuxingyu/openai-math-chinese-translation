import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GraphPower.EnhancementParameterPullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 极化子函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GraphPower.PolarizationSubfunctor

noncomputable section

/-! 在固定的全水平参数族上，存在一个使典范图像丛具有指定线丛幂的极化
这一条件，在所有测试概形上确实定义了一个子函子。
该子函子的可表性
仍有待另行构造。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} (M : Over S) {g N : ℕ} (δ : Fin g → ℕ)
variable (F : Level.Data.AbelianSchemeWithFullLevel g N M.left) (L : Line.Bundles.LineBundle F.abelian.scheme.left) (d : ℕ)

def GraphPowerPolarizationPoint {T : Over S} (y : T ⟶ M) : Prop :=
  Nonempty (PolarizationEnhancementData.GraphPowerPolarizationEnhancement δ (F.pullback y.left)
    (L.pullback (pullback.fst F.abelian.scheme.hom y.left)) d)

def graphPowerPolarizationSubfunctor : Subfunctor (yoneda.obj M) where
  obj _ := {y | GraphPowerPolarizationPoint M δ F L d y}
  map f y hy := by
    obtain ⟨D⟩ := hy
    let c : Over.mk (f.unop ≫ y).left ⟶ Over.mk y.left := Over.homMk f.unop.left rfl
    exact ⟨D.parameterPullback c⟩

def graphPowerPolarizationFunctor : (Over S)ᵒᵖ ⥤ Type u :=
  (graphPowerPolarizationSubfunctor M δ F L d).toFunctor

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GraphPower.PolarizationSubfunctor
