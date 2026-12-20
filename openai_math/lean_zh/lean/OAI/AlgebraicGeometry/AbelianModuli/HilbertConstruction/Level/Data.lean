import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Data

/-! 一个阿贝尔族及其实际的满水平结构。 -/

universe u

structure AbelianSchemeWithFullLevel (g N : ℕ) (S : AlgebraicGeometry.Scheme.{u}) where
  abelian : Abelian.Schemes.AbelianScheme g S
  level : abelian.FullLevel N

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Data
