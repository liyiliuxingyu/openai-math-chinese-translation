import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.Etale
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.Support
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域上的满射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在域上的阿贝尔概形上，满水平结构对应的倍乘态射是满射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g n : ℕ}
variable (A : Abelian.Schemes.AbelianScheme g (Spec (.of K)))

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_surjective_overField (level : A.FullLevel n) :
    Surjective (A.multiplication n).left := by
  have := A.connected_overField
  have := A.fullLevel_multiplication_etale level
  have hcl : IsClopen (Set.range (A.multiplication n).left) :=
    ⟨(A.multiplication n).left.isClosedMap.isClosed_range,
      (A.multiplication n).left.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty _))⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
