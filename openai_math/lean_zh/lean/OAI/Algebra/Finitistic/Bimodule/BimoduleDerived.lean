import OAI.Algebra.Finitistic.Bimodule.BimoduleTensor
import Mathlib.CategoryTheory.Abelian.LeftDerived
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- 左 D-模上的典范域作用。 -/
@[instance_reducible] def scalarModule (V : ModuleCat.{u} D) : Module k V := Module.compHom V (algebraMap k D)

local instance (V : ModuleCat.{u} D) : Module k V := scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- 将与任意双模 X 作实际平衡张量积的操作视为加性自函子。 -/
def tensorFunctor : ModuleCat.{u} D ⥤ ModuleCat.{u} D where
  obj V := ModuleCat.of D (tensor k D X V)
  map h := ModuleCat.ofHom (map k D X _ _ h.hom)
  map_id V := ModuleCat.hom_ext (map_id k D X V)
  map_comp h g := ModuleCat.hom_ext (map_comp k D X _ _ _ h.hom g.hom)

instance tensorFunctor_additive : (tensorFunctor k D X).Additive where
  map_add := by
    intro V W h g
    exact ModuleCat.hom_ext (map_add k D X _ _ h.hom g.hom)

/-- 将 X 与已验证的绝对 bar 投射解消作张量积。
这一构造对每个微分都应用实际的平衡张量积函子。 -/
def resolvedTensor (N : ModuleCat.{u} D) : ChainComplex (ModuleCat.{u} D) ℕ :=
  ((tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (DerivedBar.projectiveResolution k D N).complex

/-- 显式的投射 bar 解消通过 Mathlib 中取值于同伦范畴的左导出函子，
计算出模上的实际导出张量积。
推广到上有界复形和反复取总复形的情形仍须另行处理。 -/
def barComputesDerivedTensor (N : ModuleCat.{u} D) :
    (tensorFunctor k D X).leftDerivedToHomotopyCategory.obj N ≅
      (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).obj
        (resolvedTensor k D X N) :=
  (DerivedBar.projectiveResolution k D N).isoLeftDerivedToHomotopyCategoryObj
    (tensorFunctor k D X)
end DerivedBar.BimoduleTensor

end

end OAI
