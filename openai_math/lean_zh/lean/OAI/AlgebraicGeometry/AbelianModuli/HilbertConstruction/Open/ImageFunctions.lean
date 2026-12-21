import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NonvanishingRestrictionMap
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 像开集上的函数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageFunctions

noncomputable section

/-! 通过开浸入坐标卡同构搬移的正则函数。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- 拉回整体函数，再在像开集上表示它，
所得正是原函数通常的限制。 -/
theorem imageFunction_appTop (r : Γ(Y, ⊤)) :
    (f.appIso ⊤).inv (f.appTop r) = Y.presheaf.map (f ''ᵁ ⊤).leTop.op r := by
  have h : f.appTop ≫ (f.appIso ⊤).inv = Y.presheaf.map (f ''ᵁ ⊤).leTop.op :=
    (congrArg (fun a => a ≫ (f.appIso ⊤).inv) (f.app_eq_appLE (U := ⊤))).trans
      (f.appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp))
  exact ConcreteCategory.congr_hom h r

/-- 像开集的坐标环同构与限制可交换。 -/
theorem imageFunction_restrict (V : X.Opens) (r : Γ(X, ⊤)) :
    (f.appIso V).inv (X.presheaf.map V.leTop.op r) =
      Y.presheaf.map (f.opensFunctor.map V.leTop).op ((f.appIso ⊤).inv r) :=
  ConcreteCategory.congr_hom (f.appIso_inv_naturality V.leTop.op) r

/-- 将拉回函数通过两张开坐标卡表示，所得正是通过外层坐标卡
在像开集上的表达式的限制。 -/
theorem imageFunction_iterated (g : Y ⟶ Z) [IsOpenImmersion g] (r : Γ(Y, ⊤)) :
    (g.appIso (f ''ᵁ ⊤)).inv ((f.appIso ⊤).inv (f.appTop r)) =
      Z.presheaf.map (g.opensFunctor.map (f ''ᵁ ⊤).leTop).op ((g.appIso ⊤).inv r) :=
  (congrArg (fun a : Γ(Y, f ''ᵁ ⊤) => (g.appIso (f ''ᵁ ⊤)).inv a)
    (imageFunction_appTop f r)).trans (imageFunction_restrict g (f ''ᵁ ⊤) r)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageFunctions
