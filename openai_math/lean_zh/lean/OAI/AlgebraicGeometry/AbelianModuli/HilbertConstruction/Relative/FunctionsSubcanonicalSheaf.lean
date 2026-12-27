import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphicBundleHomSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 次典范拓扑下的函数层 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.FunctionsSubcanonicalSheaf

noncomputable section

/-! 对次典范拓扑，正则函数以及同构的线丛之间的映射都构成层。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical]

theorem relativeFunctionPresheaf_isSheaf_subcanonical (S : Scheme.{u}) :
    Presheaf.IsSheaf (J.over S) (AffineLineFunctions.relativeFunctionPresheaf S) :=
  (Presheaf.isSheaf_of_iso_iff (J := J.over S) (AffineLineFunctions.relativeFunctionPresheafIso S)).mp
    ((isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))

theorem lineBundleHomPresheaf_isSheaf_subcanonical_of_iso {X : Scheme.{u}}
    (L M : Line.Bundles.LineBundle X) (e : L.sheaf ≅ M.sheaf) :
    Presheaf.IsSheaf (J.over X) (Module.HomPresheaf.moduleHomPresheaf L.sheaf M.sheaf) :=
  (Presheaf.isSheaf_of_iso_iff (IsomorphicBundleHomSheaf.lineBundleHomPresheafScalarIso L M e)).mpr
    (relativeFunctionPresheaf_isSheaf_subcanonical J X)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.FunctionsSubcanonicalSheaf
