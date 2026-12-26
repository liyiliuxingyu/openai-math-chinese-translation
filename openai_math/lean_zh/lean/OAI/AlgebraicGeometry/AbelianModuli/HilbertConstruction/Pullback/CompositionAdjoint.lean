import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AdjointConjugateNormalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 复合的伴随 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.CompositionAdjoint

noncomputable section

/-! 按复合拉回的伴随关系对概形上模层的实际拉回复合同构作归一化。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem pullbackComposition_homEquiv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) {Q : X.Modules}
    (φ : (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj M ⟶ Q) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M Q
        ((Scheme.Modules.pullbackComp f g).inv.app M ≫ φ) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv M Q φ ≫
          (Scheme.Modules.pushforwardComp f g).hom.app Q := by
  have h := AdjointConjugateNormalization.adjunction_homEquiv_precomp_conjugate
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv φ
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.CompositionAdjoint
