import OAI.Algebra.Finitistic.Bimodule.BimoduleBar
import OAI.Algebra.Finitistic.Bimodule.BimoduleDerived
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- 典范的标量限制与给定的每个相容域作用一致。 -/
theorem scalarModule_eq (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] :
    scalarModule k D (ModuleCat.of D V) = (inferInstance : Module k V) := by
  apply Module.ext
  funext c v
  exact IsScalarTower.algebraMap_smul D c v

/-- 范畴论中的张量积函子与按平衡关系直接取商之间的相容性。 -/
def tensorFunctorObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] :
    (tensorFunctor k D X).obj (ModuleCat.of D V) ≅ ModuleCat.of D (tensor k D X V) := by
  have h := scalarModule_eq k D V
  cases h
  exact Iso.refl _

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
/-- 标量作用的相容性对每个 D-线性映射都具有自然性。 -/
theorem tensorFunctorObjIso_natural (V W : Type u)
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]
    (h : V →ₗ[D] W) :
    (tensorFunctor k D X).map (ModuleCat.ofHom h) ≫ (tensorFunctorObjIso k D X W).hom =
      (tensorFunctorObjIso k D X V).hom ≫ ModuleCat.ofHom (map k D X V W h) := by
  have hV := scalarModule_eq k D V
  have hW := scalarModule_eq k D W
  cases hV
  cases hW
  rfl

local instance (V : ModuleCat.{u} D) : Module k V := scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- 范畴论中的导出解消模型与显式构造的平衡 bar 复形一致。 -/
def resolvedTensorIso (N : ModuleCat.{u} D) :
    resolvedTensor k D X N ≅ tensorResolution k D X N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => tensorFunctorObjIso k D X (DerivedBar.term k D N (n+1)))
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      simpa only [tensorResolution, resolvedTensor, DerivedBar.projectiveResolution,
        DerivedBar.complex, ChainComplex.of_d, Functor.mapHomologicalComplex_obj_d] using (tensorFunctorObjIso_natural k D X (DerivedBar.term k D N (j+1+1))
        (DerivedBar.term k D N (j+1)) (DerivedBar.differential k D N (j+1))).symm)

/-- 以任意双模为系数的具体双侧 bar 复形计算出模的实际导出张量积。
无须假设平坦性，也未用普通张量幂代替导出张量幂。 -/
def explicitBarComputesDerivedTensor (N : ModuleCat.{u} D) :
    (tensorFunctor k D X).leftDerivedToHomotopyCategory.obj N ≅
      (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).obj
        (barComplex k D X N) :=
  barComputesDerivedTensor k D X N ≪≫
    (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).mapIso
      (resolvedTensorIso k D X N ≪≫ tensorResolutionIso k D X N)

/-- 利用显式双侧 bar 复形计算实际的左导出张量积同调（Tor）。 -/
def barHomologyIso (N : ModuleCat.{u} D) (i : ℕ) :
    ((tensorFunctor k D X).leftDerived i).obj N ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (ComplexShape.down ℕ) i).obj
        (barComplex k D X N) :=
  (DerivedBar.projectiveResolution k D N).isoLeftDerivedObj (tensorFunctor k D X) i ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (ComplexShape.down ℕ) i).mapIso
      (resolvedTensorIso k D X N ≪≫ tensorResolutionIso k D X N)
end DerivedBar.BimoduleTensor

end

end OAI
