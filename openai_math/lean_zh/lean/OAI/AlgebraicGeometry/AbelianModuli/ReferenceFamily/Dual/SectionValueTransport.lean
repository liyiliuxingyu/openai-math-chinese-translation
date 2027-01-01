import OAI.RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 截面取值的输运 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.SectionValueTransport

noncomputable section

/-! 整体的对偶数截面值沿实际交换的
概形三角图输运。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

theorem dualSectionValue_transport {X Y : Scheme}
    (p : Spec (.of (DualNumber ℂ)) ⟶ X) (f : X ⟶ Y)
    (q : Spec (.of (DualNumber ℂ)) ⟶ Y) (h : p ≫ f = q) (s : Γ(Y, ⊤)) :
    RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue p (f.appTop s) = RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue q s :=
  (RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue_pullback p f s).symm.trans
    (congrArg (fun t : Spec (.of (DualNumber ℂ)) ⟶ Y => RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue t s) h)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.SectionValueTransport
