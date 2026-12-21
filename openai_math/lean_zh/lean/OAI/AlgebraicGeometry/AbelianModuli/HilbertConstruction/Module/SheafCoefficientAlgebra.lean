import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.ScalarRingAction
import Mathlib.Algebra.Algebra.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 层的系数代数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SheafCoefficientAlgebra

noncomputable section

/-! 给定到整体正则函数环的实际系数映射，每个模层的自同态环就成为一个系数代数。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v

abbrev moduleSheafCoefficientAlgebra {K : Type v} [CommRing K] {X : Scheme.{u}}
    (c : K →+* Γ(X, ⊤)) (M : X.Modules) : Algebra K (End M) :=
  ((Global.ScalarRingAction.globalModuleScalarRingHom M).comp c).toAlgebra' (fun k φ =>
    (Global.ModuleScalars.globalModuleScalar_natural (c k) φ).symm)

theorem moduleSheafCoefficientAlgebra_map {K : Type v} [CommRing K] {X : Scheme.{u}}
    (c : K →+* Γ(X, ⊤)) (M : X.Modules) (k : K) :
    @algebraMap K (End M) _ _ (moduleSheafCoefficientAlgebra c M) k =
      Global.ModuleScalars.globalModuleScalar M (c k) := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SheafCoefficientAlgebra
