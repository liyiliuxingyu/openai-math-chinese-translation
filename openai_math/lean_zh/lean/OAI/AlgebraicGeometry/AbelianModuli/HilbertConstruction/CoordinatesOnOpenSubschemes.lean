import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.CoordinateValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 开子概形上的坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoordinatesOnOpenSubschemes

noncomputable section

/-! 直接在原概形的一个开子集上表述局部坐标恒等式。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {M : X.Modules}

/-- 利用 `U` 上的函数与相应开子概形上的函数之间的典范同构，
直接在 `Γ(M,U)` 中写出局部坐标公式。 -/
theorem local_frameCoordinate_value_on_open (U : X.Opens)
    (s t : Line.Bundles.structureModule X ⟶ M) [IsIso (Ample.LineBundles.pullbackSection U.ι s)] :
    t.app U (1 : Γ(X, U)) =
      U.topIso.hom (Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection U.ι s) (Ample.LineBundles.pullbackSection U.ι t)) •
        s.app U (1 : Γ(X, U)) := by
  let j : U ⟶ U.ι ''ᵁ ⊤ := eqToHom U.ι_image_top.symm
  let c := Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection U.ι s) (Ample.LineBundles.pullbackSection U.ι t)
  have hv := Local.CoordinateValues.local_frameCoordinate_value U.ι s t
  have hmap := congrArg (fun z : Γ(M, U.ι ''ᵁ ⊤) => M.presheaf.map j.op z) hv
  have hm := M.map_smul j ((U.ι.appIso ⊤).inv c) (s.app (U.ι ''ᵁ ⊤) (1 : Γ(X, U.ι ''ᵁ ⊤)))
  have hs : M.presheaf.map j.op (s.app (U.ι ''ᵁ ⊤) (1 : Γ(X, U.ι ''ᵁ ⊤))) =
      s.app U (1 : Γ(X, U)) := (M.unitHomEquiv s).property j.op
  have ht : M.presheaf.map j.op (t.app (U.ι ''ᵁ ⊤) (1 : Γ(X, U.ι ''ᵁ ⊤))) =
      t.app U (1 : Γ(X, U)) := (M.unitHomEquiv t).property j.op
  have hc : X.presheaf.map j.op ((U.ι.appIso ⊤).inv c) = U.topIso.hom c := by
    rw [U.ι_appIso]
    rfl
  exact ht.symm.trans (hmap.trans (hm.trans
    (congrArg₂ (fun a : Γ(X, U) => fun z : Γ(M, U) => a • z) hc hs)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoordinatesOnOpenSubschemes
