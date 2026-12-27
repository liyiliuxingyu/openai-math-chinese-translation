import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafSectionRanges
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 截面的自同态 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.SectionEndomorphisms

noncomputable section

/-! 在一个开集上取截面把层自同态送到线性自同态，并保持自同态环的运算。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

def moduleSheafSectionEndRingHom : End M →+* Module.End Γ(X, U) Γ(M, U) where
  toFun p := IdempotentSheafSectionRanges.moduleSheafSectionLinearMap p U
  map_one' := by ext x; rfl
  map_mul' p q := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' p q := by ext x; rfl

theorem moduleSheafSectionEndRingHom_apply (p : End M) (s : Γ(M, U)) :
    moduleSheafSectionEndRingHom M U p s = p.app U s := rfl

theorem moduleSheafSum_app {I : Type v} [Fintype I] (p : I → End M) (s : Γ(M, U)) :
    (∑ i : I, p i).app U s = ∑ i : I, (p i).app U s := by
  have h := congrArg (fun f : Module.End Γ(X, U) Γ(M, U) => f s)
    (map_sum (moduleSheafSectionEndRingHom M U) p Finset.univ)
  simpa only [LinearMap.sum_apply, moduleSheafSectionEndRingHom_apply] using h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.SectionEndomorphisms
