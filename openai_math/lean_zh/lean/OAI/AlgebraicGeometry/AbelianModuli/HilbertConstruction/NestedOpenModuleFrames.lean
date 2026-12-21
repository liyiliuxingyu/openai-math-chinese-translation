import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 嵌套开集上的模标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NestedOpenModuleFrames

noncomputable section

/-! 将一个实际的结构模标架限制到较小的开集上。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def nestedRestrictionIso {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (M : X.Modules) : M.restrict V.ι ≅
      (M.restrict U.ι).restrict (X.homOfLE h) :=
  (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M

def nativeOpenFrame {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens}
    (h : V ≤ U) (e : M.restrict U.ι ≅ Line.Bundles.structureModule U.toScheme) :
    M.restrict V.ι ≅ Line.Bundles.structureModule V.toScheme :=
  nestedRestrictionIso h M ≪≫
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (X.homOfLE h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NestedOpenModuleFrames
