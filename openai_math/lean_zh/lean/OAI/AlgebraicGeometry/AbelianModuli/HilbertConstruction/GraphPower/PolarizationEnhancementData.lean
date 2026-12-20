import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Data
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.GraphBundles
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Classes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 极化增强数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GraphPower.PolarizationEnhancementData

noncomputable section

/-! 全水平阿贝尔族上具体给出的对偶对象、极化和线丛幂的比较。
它们的模类的唯一性另证。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

structure GraphPowerPolarizationEnhancement {S : Scheme.{u}} {g N : ℕ}
    (δ : Fin g → ℕ) (F : Level.Data.AbelianSchemeWithFullLevel g N S)
    (L : Line.Bundles.LineBundle F.abelian.scheme.left) (d : ℕ) where
  dual : Dual.Data.DualAbelianData F.abelian
  polarization : PolarizationData.Polarization dual δ
  powerIso : Nonempty (L.sheaf ≅ ((PoincareGraph.Bundles.poincareGraphBundle dual polarization.isogeny.hom).tensorPower d).sheaf)

namespace GraphPowerPolarizationEnhancement
variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ} {F : Level.Data.AbelianSchemeWithFullLevel g N S}
variable {L : Line.Bundles.LineBundle F.abelian.scheme.left} {d : ℕ}

def object (D : GraphPowerPolarizationEnhancement δ F L d) : PolarizationData.PolarizedAbelianWithFullLevel g δ N S where
  abelian := F.abelian
  dual := D.dual
  polarization := D.polarization
  level := F.level

end GraphPowerPolarizationEnhancement

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GraphPower.PolarizationEnhancementData
