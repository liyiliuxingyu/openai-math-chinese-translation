import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverageFormula
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.ScalarBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 特征标平均的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAveragePullback

noncomputable section

/-! 特征标平均与层的拉回可交换，这里也要拉回系数函数和平移作用。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v
variable {K : Type u} [Field K] {X Y : Scheme.{u}} {G : Type v} [CommGroup G] [Fintype G]

theorem sheafCharacterAverage_map (F : X.Modules ⥤ Y.Modules) [F.Additive]
    (c : K →+* Γ(X, ⊤)) (d : K →+* Γ(Y, ⊤)) (M : X.Modules)
    (hc : ∀ r : K, F.map (Global.ModuleScalars.globalModuleScalar M (c r)) = Global.ModuleScalars.globalModuleScalar (F.obj M) (d r))
    (ρ : G →* End M) (χ : G →* Kˣ) :
    F.map (CharacterAverages.sheafCharacterAverage c M ρ χ) =
      CharacterAverages.sheafCharacterAverage d (F.obj M) ((F.mapEnd M).comp ρ) χ := by
  rw [CharacterAverageFormula.sheafCharacterAverage_formula, CharacterAverageFormula.sheafCharacterAverage_formula]
  simp only [F.map_comp, F.map_sum, hc, MonoidHom.comp_apply, Functor.mapEnd_apply]

theorem sheafCharacterAverage_pullback (f : Y ⟶ X) (c : K →+* Γ(X, ⊤))
    (M : X.Modules) (ρ : G →* End M) (χ : G →* Kˣ) :
    (Scheme.Modules.pullback f).map (CharacterAverages.sheafCharacterAverage c M ρ χ) =
      CharacterAverages.sheafCharacterAverage (f.appTop.hom.comp c) ((Scheme.Modules.pullback f).obj M)
        (((Scheme.Modules.pullback f).mapEnd M).comp ρ) χ :=
  sheafCharacterAverage_map _ c _ M (fun r => Global.ScalarBaseChange.globalModuleScalar_pullback f M (c r)) ρ χ

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAveragePullback
