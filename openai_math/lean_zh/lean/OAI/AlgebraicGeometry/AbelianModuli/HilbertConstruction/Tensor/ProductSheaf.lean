import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量积层 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf

noncomputable section

/-!
模层的实际张量积由底层模预层的逐点张量积
经层化得到。其泛性质由已经证明的
层化伴随性导出。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory

universe u

variable {X : Scheme.{u}}

local instance (X : Scheme.{u}) : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

local instance (X : Scheme.{u}) : SymmetricCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

/-- 两个实际模层的张量积。 -/
def tensorModule (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M.val N.val)

/-- 以张量层为源的态射就是截面上的自然双线性映射，
这里用预层的逐点张量积来表述这些映射。 -/
def tensorModuleHomEquiv (M N P : X.Modules) :
    (tensorModule M N ⟶ P) ≃
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶ P.val) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ P

/-- 与结构层作张量积得到原来的模层。 -/
def tensorModuleUnitLeftIso (M : X.Modules) :
    tensorModule (Line.Bundles.structureModule X) M ≅ M := by
  have : IsIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).counit := inferInstance
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (λ_ M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

/-- 层的张量积具有对称性。 -/
def tensorModuleCommIso (M N : X.Modules) : tensorModule M N ≅ tensorModule N M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (CategoryTheory.BraidedCategory.braiding M.val N.val)

/-- 两个因子上的同构诱导其张量层之间的同构。 -/
def tensorModuleCongr {M M' N N' : X.Modules} (e : M ≅ M') (f : N ≅ N') :
    tensorModule M N ≅ tensorModule M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    ((Scheme.Modules.toPresheafOfModules X).mapIso e ⊗ᵢ
      (Scheme.Modules.toPresheafOfModules X).mapIso f)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf
