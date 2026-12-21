import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PresheafScalarAction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 预层自同态的分量 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.PresheafComponentEnd

noncomputable section

/-! 将模预层的自同态在某个开集上求值，给出一个以系数环上线性自同态所成的环为目标的环同态。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def modulePresheafComponentEndRingHom {X : Scheme.{u}} {R : Type u} [CommRing R]
    (F : TopCat.Presheaf (ModuleCat.{u} R) X) (U : X.Opens) :
    End F →+* Module.End R (F.obj (.op U)) where
  toFun e := (e.app (.op U)).hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.PresheafComponentEnd
