import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.RationalFiberFiniteMorphism
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FiniteClosedFibers
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.FiberClosedSupport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拉回丰沛时的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AmplePullbackFiniteness

noncomputable section

/-! 设一个固有态射的目标是在代数闭域上局部有限型的概形。若某个线丛的拉回丰沛，则该态射有限。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem proper_isFinite_of_ample_pullback
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p] [IsSeparated p]
    (L : Line.Bundles.LineBundle Y) (hL : (L.pullback f).IsAmple) : IsFinite f := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  apply FiniteClosedFibers.proper_isFinite_of_finite_closedFibers f
  apply Rational.FiberClosedSupport.closedFiber_finite_of_rationalFibers f p
  intro a ha
  have : IsClosedImmersion (a ≫ p) := ha.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of K))))
  have : IsClosedImmersion a := IsClosedImmersion.of_comp a p
  exact Ample.RationalFiberFiniteMorphism.ample_pullback_rationalFiber_isFinite f a L hL

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AmplePullbackFiniteness
