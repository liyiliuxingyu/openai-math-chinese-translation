import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 沿基底映射的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.BaseMapPullback

noncomputable section

/-! 参数概形之间的映射典范地把族的迭代拉回与沿测试概形结构映射的拉回等同起来。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def overBaseMapPullbackIso {S : Scheme.{u}} {T M : Over S} (c : T ⟶ M) (A : Over S) :
    (Over.pullback T.hom).obj A ≅ (Over.pullback c.left).obj ((Over.pullback M.hom).obj A) :=
  eqToIso (congrArg (fun f : T.left ⟶ S => (Over.pullback f).obj A) c.w.symm) ≪≫
    (Over.pullbackComp c.left M.hom).app A

def overBaseMapPullbackMorphism {S : Scheme.{u}} {T M A B : Over S} (c : T ⟶ M)
    (h : (Over.pullback c.left).obj ((Over.pullback M.hom).obj A) ⟶
      (Over.pullback c.left).obj ((Over.pullback M.hom).obj B)) :
    (Over.pullback T.hom).obj A ⟶ (Over.pullback T.hom).obj B :=
  (overBaseMapPullbackIso c A).hom ≫ h ≫ (overBaseMapPullbackIso c B).inv

theorem overBaseMapPullbackMorphism_isIso_iff {S : Scheme.{u}} {T M A B : Over S} (c : T ⟶ M)
    (h : (Over.pullback c.left).obj ((Over.pullback M.hom).obj A) ⟶
      (Over.pullback c.left).obj ((Over.pullback M.hom).obj B)) :
    IsIso (overBaseMapPullbackMorphism c h) ↔ IsIso h := by
  simp only [overBaseMapPullbackMorphism, isIso_comp_left_iff, isIso_comp_right_iff]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.BaseMapPullback
