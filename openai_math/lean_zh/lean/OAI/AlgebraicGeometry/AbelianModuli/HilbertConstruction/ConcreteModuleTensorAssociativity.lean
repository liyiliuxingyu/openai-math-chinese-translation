import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MonoidalTensorComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 具体的模张量积结合律 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConcreteModuleTensorAssociativity

noncomputable section

/-! 任意模层的实际层化张量积的结合律。 -/
open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
universe u
local instance actualAssocModuleMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Module.SheafMonoidal.moduleMonoidalCategory X

def actualModuleTensorAssoc {X : Scheme.{u}} (M N P : X.Modules) :
    Tensor.ProductSheaf.tensorModule (Tensor.ProductSheaf.tensorModule M N) P ≅ Tensor.ProductSheaf.tensorModule M (Tensor.ProductSheaf.tensorModule N P) :=
  (Module.MonoidalTensorComparison.moduleMonoidalTensorIso (Tensor.ProductSheaf.tensorModule M N) P).symm ≪≫
    ((Module.MonoidalTensorComparison.moduleMonoidalTensorIso M N).symm ⊗ᵢ Iso.refl P) ≪≫
    α_ M N P ≪≫ (Iso.refl M ⊗ᵢ Module.MonoidalTensorComparison.moduleMonoidalTensorIso N P) ≪≫
    Module.MonoidalTensorComparison.moduleMonoidalTensorIso M (Tensor.ProductSheaf.tensorModule N P)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConcreteModuleTensorAssociativity
