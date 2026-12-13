import OAI.Algebra.Finitistic.Bar.PatternTensorCoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.Multibar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (V W : Type u) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
  [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]

/-- 范畴中的自由 bar 微分与使用给定标量定义的微分一致。 -/
theorem freeBarObjIso_d (n : ℕ) :
    ((barFunctor k D).obj (ModuleCat.of D V)).d (n+1) n ≫
      (freeBarObjIso k D V n).hom =
    (freeBarObjIso k D V (n+1)).hom ≫
      ModuleCat.ofHom (DerivedBar.differential k D V (n+1)) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  simp only [barFunctor, complex, ChainComplex.of_d]
  rfl

/-- X-bar 微分保留原有的非交换双模作用。 -/
theorem twoSidedBarObjIso_d (n : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj (ModuleCat.of D V)).d (n+1) n ≫
      (twoSidedBarObjIso k D X V n).hom =
    (twoSidedBarObjIso k D X V (n+1)).hom ≫
      ModuleCat.ofHom (BimoduleTensor.barDifferential k D X V n) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  simp only [BimoduleTensor.twoSidedBarFunctor, BimoduleTensor.barComplex, ChainComplex.of_d]
  rfl

/-- 标量相干性对输入模之间的每个 D-线性映射都具有自然性。 -/
theorem freeBarObjIso_map (f : V →ₗ[D] W) (n : ℕ) :
    ((barFunctor k D).map (ModuleCat.ofHom f)).f n ≫ (freeBarObjIso k D W n).hom =
    (freeBarObjIso k D V n).hom ≫ ModuleCat.ofHom (termMap k D V W f (n+1)) := by
  have hv := BimoduleTensor.scalarModule_eq k D V
  have hw := BimoduleTensor.scalarModule_eq k D W
  cases hv
  cases hw
  rfl

/-- 范畴中 X-bar 构造的所有竖直映射均化为具体的张量积映射。 -/
theorem twoSidedBarObjIso_map (f : V →ₗ[D] W) (n : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).map (ModuleCat.ofHom f)).f n ≫
      (twoSidedBarObjIso k D X W n).hom =
    (twoSidedBarObjIso k D X V n).hom ≫ ModuleCat.ofHom
      (AlgebraTensorModule.lTensor D X ((termMap k D V W f n).restrictScalars k)) := by
  have hv := BimoduleTensor.scalarModule_eq k D V
  have hw := BimoduleTensor.scalarModule_eq k D W
  cases hv
  cases hw
  rfl
end DerivedBar.Multibar

end

end OAI
