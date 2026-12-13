import OAI.AlgebraicGeometry.PELModuli.IntegralModel.Definitions
import OAI.AlgebraicGeometry.PELModuli.IntegralModel.ProjectiveModelsAlbanese
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 生成性 -/

namespace OAI.AlgebraicGeometry.PELModuli.IntegralModel.Generation

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.PELModuli.IntegralModel.ProjectiveModelsAlbanese

/-! IntegralModel 的命题陈述，其证明由已完成的形式化给出。 -/

/-- IntegralModel 涵盖射影 PEL 整模型、Albanese 的 H¹ 比较，
以及点差的有限和所给出的映射在所有几何纤维上的一致满射性。 -/
theorem projective_models_and_albanese_generation
    {E K : Type}
    [Field E] [NumberField E] [Algebra ℚ E]
    [NumberField.IsCMField E] [IsGalois ℚ E]
    [Field K] [NumberField K]
    (s : ℕ) (hs : 0 < s)
    (hdegree : Module.finrank ℚ E = 2 * s)
    (P : AbelianModuli.ReferenceFamily.Datum.RankThreePELDatum E s)
    (hP : P.IsAdmissible)
    (iota : E →+* K) (κ : K →+* ℂ)
    (h_embedding : κ.comp iota = P.μ)
    (N : ℕ) (hN : PEL.Has.IsSufficientlyDeepFullLevel P N)
    (M : AbelianModuli.ReferenceFamily.Models.FinePELModel P iota N)
    (hM : M.IsFine) :
    ∃ B : Base.ArithmeticBaseExtension K κ,
      IsUnit (N : B.R) ∧
      ∃ T : PEL.Has.IntegralPELSpread P iota κ N M.space M.universal B,
        PEL.Has.IntegralPELSpread.IsReducedPELModuli P T ∧
        Smooth T.toOver.hom ∧
        IsProper T.toOver.hom ∧
        Components.RelativelyProjective T.toOver ∧
        ∃ (r : ℕ) (D : Components.ComponentAlbaneseData T.toOver r)
          (e : (∐ D.S) ≅ T.toOver),
          (∀ j : Fin r,
            Smooth (D.S j).hom ∧
            IsProper (D.S j).hom ∧
            Components.RelativelyProjective (D.S j) ∧
            GeometricallyConnected (D.S j).hom ∧
            Smooth (D.A j).X.hom ∧
            IsProper (D.A j).X.hom ∧
            GeometricallyConnected (D.A j).X.hom ∧
            D.IsComplexAlbanese B.complexPoint j) ∧
          Function.Bijective
            (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 1
              (D.totalComplexMap B.complexPoint e)).hom ∧
          (∀ j : Fin r, ∃ n : ℕ, 0 < n ∧
            ∀ t : Base.GeometricPoint B.base,
              Function.Surjective (D.sumOfDifferences j n t)) := by
  exact ProjectiveModelsAlbanese.projective_models_and_albanese_generation_unconditional
    s hs hdegree P hP iota κ h_embedding N hN M hM

end

end OAI.AlgebraicGeometry.PELModuli.IntegralModel.Generation
