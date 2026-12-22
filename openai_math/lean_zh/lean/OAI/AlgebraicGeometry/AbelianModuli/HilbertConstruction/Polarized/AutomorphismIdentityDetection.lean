import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.UnitSubgroup
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 自同构的恒等性判别 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 根据单位的取值可以判别极化自同构是否为恒等自同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable {A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S}

theorem Moduli.Isomorphisms.LevelPreservingIso.eq_refl_of_endRingUnit_eq_one (e : Moduli.Isomorphisms.LevelPreservingIso A A)
    (he : e.endRingUnit.val = 1) : e = Moduli.Isomorphisms.LevelPreservingIso.refl A :=
  Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e (Moduli.Isomorphisms.LevelPreservingIso.refl A)
    (congrArg (fun f : A.abelian.EndRing => f.toMul.hom.hom) he)

theorem Moduli.Isomorphisms.LevelPreservingIso.automorphismUnit_refl : (Moduli.Isomorphisms.LevelPreservingIso.refl A).automorphismUnit = 1 :=
  Subtype.ext Moduli.Isomorphisms.LevelPreservingIso.endRingUnit_refl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
