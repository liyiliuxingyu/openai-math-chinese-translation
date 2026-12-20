import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.IsoFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 保水平结构同构的遗忘映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoForget

noncomputable section

/-! 遗忘极化和满水平结构，得到指向底层族同构函子的单射自然映射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

def familyLevelIsoForget : LevelIsoFunctor.familyLevelIsoFunctor A B ⟶ IsoFunctor.familyIsoFunctor A.abelian.scheme B.abelian.scheme where
  app T := TypeCat.ofHom (fun (e : Moduli.Isomorphisms.LevelPreservingIso (A.pullback T.unop.hom)
    (B.pullback T.unop.hom)) => e.abelian)
  naturality _ _ c := by
    apply ConcreteCategory.hom_ext
    intro e
    apply Iso.ext
    exact Moduli.Isomorphisms.LevelPreservingIso.atParameterPoint_abelian_hom A B c.unop e

theorem familyLevelIsoForget_injective (T : Over S) :
    Function.Injective ((familyLevelIsoForget A B).app (.op T)) := by
  intro e f h
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian
  exact congrArg Iso.hom h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoForget
