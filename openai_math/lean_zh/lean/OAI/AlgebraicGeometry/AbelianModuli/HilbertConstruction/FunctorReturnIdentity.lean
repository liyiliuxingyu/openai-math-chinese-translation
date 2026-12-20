import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpecIsoProjections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 函子作用后复合回原对象的恒等式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FunctorReturnIdentity

noncomputable section

/-! 将函子作用后返回原对象的同构改写为显式逆映射的复合。 -/
open _root_.CategoryTheory
theorem functorReturnIdentity {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (e : X ≅ Y) (k : F.obj Y ≅ F.obj X)
    (h : (F.mapIso e.symm ≪≫ k.symm).hom = 𝟙 (F.obj Y)) :
    F.map e.inv ≫ k.inv = 𝟙 (F.obj Y) := h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FunctorReturnIdentity
