import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 非分歧性与拟有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnramifiedQuasiFinite

noncomputable section

/-! 非分歧态射是局部拟有限的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem locallyQuasiFinite_of_unramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] : LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    have hf := f.formallyUnramified_appLE hU hV e
    have ht := f.finiteType_appLE hU hV e
    algebraize [(f.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnramifiedQuasiFinite
