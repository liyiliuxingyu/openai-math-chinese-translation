import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.GroupIsomorphisms
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Scheme
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ConstantScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 变换一个选定的满水平结构的显式参数。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {g N : ℕ} {S : Scheme.{u}}

/-- 有限标准有序水平群的自同构。 -/
abbrev Level.Parameters.LevelLabelAut (g N : ℕ) :=
  Multiplicative (Fin (2 * g) → ZMod N) ≃* Multiplicative (Fin (2 * g) → ZMod N)

section

variable {A : Abelian.Schemes.AbelianScheme g S}

/-- 相对于选定的水平结构，每个水平结构都由标准有序标号的一次变换给出。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.changeEquiv (base : A.FullLevel N) : A.FullLevel N ≃
    (Constant.GroupMaps.constantGroupFunctor S (Multiplicative (Fin (2 * g) → ZMod N)) ≅
      Constant.GroupMaps.constantGroupFunctor S (Multiplicative (Fin (2 * g) → ZMod N))) where
  toFun level := level ≪≫ base.symm
  invFun e := e ≪≫ base
  left_inv level := by
    apply Iso.ext
    change (level.hom ≫ base.inv) ≫ base.hom = level.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun a => level.hom ≫ a) base.inv_hom_id).trans (Category.comp_id _))
  right_inv e := by
    apply Iso.ext
    change (e.hom ≫ base.hom) ≫ base.inv = e.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun a => e.hom ≫ a) base.hom_inv_id).trans (Category.comp_id _))

/-- 在任意基底上，水平变换就是局部常值的标号自同构。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.labelsEquiv [NeZero N] (base : A.FullLevel N) :
    A.FullLevel N ≃ LocallyConstant S (Level.Parameters.LevelLabelAut g N) :=
  base.changeEquiv.trans Constant.GroupIsomorphisms.constantGroupIsoEquiv

end

/-- 有序满水平结构变换的分裂概形。 -/
def Level.Parameters.levelParameterScheme (g N : ℕ) (S : Scheme.{u}) : Over S :=
  ConstantScheme.Iff.constantScheme S (ULift.{u} (Level.Parameters.LevelLabelAut g N))

/-- 固定一个水平结构后，以其参数概形为目标的态射对每个基变换所得阿贝尔概形
上的全部水平结构进行分类。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.parameterEquiv {A : Abelian.Schemes.AbelianScheme g S} [NeZero N]
    (base : A.FullLevel N) (T : Over S) :
    (T ⟶ Level.Parameters.levelParameterScheme g N S) ≃ (A.pullback T.hom).FullLevel N :=
  ((ConstantScheme.Iff.constantSchemePointsEquiv S _ T).trans (LocallyConstant.congrRight Equiv.ulift)).trans
    ((base.pullback T.hom).labelsEquiv).symm

instance Level.Parameters.levelParameterScheme_etale (g N : ℕ) (S : Scheme.{u}) :
    Etale (Level.Parameters.levelParameterScheme g N S).hom := Level.Scheme.constantScheme_etale S _

instance Level.Parameters.levelParameterScheme_finite (g N : ℕ) (S : Scheme.{u}) [NeZero N] :
    IsFinite (Level.Parameters.levelParameterScheme g N S).hom := Finite.ConstantScheme.constantScheme_finite

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
