import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.PointBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Graph.ExternalTensorBundle
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 点对应线丛的外张量平方 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 阿贝尔概形上的加法有一个实际的截面。沿加法拉回点所对应的 Poincaré 线丛，得到它的外张量平方。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

theorem Abelian.Schemes.AbelianScheme.addition_section {S : Scheme.{u}} {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S) :
    lift (𝟙 A.scheme) (1 : A.scheme ⟶ A.scheme) ≫
      (fst A.scheme A.scheme * snd A.scheme A.scheme) = 𝟙 A.scheme := by
  rw [MonObj.comp_mul, lift_fst, lift_snd, mul_one]

variable {K : Type u} [Field K] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))}
variable (D : Dual.Data.DualAbelianData A)

def Dual.Data.DualAbelianData.poincarePointBundle_additionIso (f : 𝟙_ (Over (Spec (.of K))) ⟶ D.abelian.scheme) :
    ((D.poincarePointBundle f).pullback
      (fst A.scheme A.scheme * snd A.scheme A.scheme).left).sheaf ≅
    (Graph.ExternalTensorBundle.externalTensorBundle (A := A.scheme) (B := A.scheme)
      (D.poincarePointBundle f) (D.poincarePointBundle f)).sheaf :=
  D.poincarePointBundle_pullbackIso f (fst A.scheme A.scheme * snd A.scheme A.scheme) ≪≫
    (D.poincarePair_mul_right (toUnit (A.scheme ⊗ A.scheme) ≫ f)
      (fst A.scheme A.scheme) (snd A.scheme A.scheme)).some ≪≫
    Tensor.ProductSheaf.tensorModuleCongr (D.poincarePointBundle_pullbackIso f (fst A.scheme A.scheme)).symm
      (D.poincarePointBundle_pullbackIso f (snd A.scheme A.scheme)).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
