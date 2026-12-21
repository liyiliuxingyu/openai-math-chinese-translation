import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SectionTensorComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积的截面取值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.TensorSectionValues

noncomputable section

/-! 模截面比较映射中纯张量的层截面取值有显式表达式，即用基变换后的标量乘以通过伴随单位得到的拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem moduleSectionTensorComparisonApp_value
    {X Y : Scheme.{u}} {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : Y ⟶ X) (f : R →+* Γ(X, ⊤)) (M : X.Modules) (q : B →+* Γ(Y, ⊤))
    (hq : q.comp (algebraMap R B) = a.appTop.hom.comp f) (U : X.Opens) (b : B)
    (x : (Coefficient.ModulePresheaf.coefficientModulePresheaf f M).obj (.op U)) :
    (show Γ((Scheme.Modules.pullback a).obj M, a ⁻¹ᵁ U) from
      SectionTensorComparison.moduleSectionTensorComparisonApp a f M q hq U (b ⊗ₜ[R] x)) =
        Y.presheaf.map (a ⁻¹ᵁ U).leTop.op (q b) •
          (show Γ((Scheme.Modules.pullback a).obj M, a ⁻¹ᵁ U) from
            ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M).app U x) := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.TensorSectionValues
