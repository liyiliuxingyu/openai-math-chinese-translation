import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CohomologyEulerAdditivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CohomologyBound
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 上同调 Euler 示性数的可加性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.CohomologyEulerAdditivity

noncomputable section

/-! 在域上的固有概形上，凝聚层上同调的 Euler 示性数对短正合列可加。从几何性质推出有限性和上同调的界。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem proper_coherent_euler_additive
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₁.IsFiniteType]
    [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType]
    [S.X₃.IsQuasicoherent] [S.X₃.IsFiniteType] :
    CohomologyEulerCharacteristic.coefficientEulerCharacteristic p S.X₂ =
      CohomologyEulerCharacteristic.coefficientEulerCharacteristic p S.X₁ + CohomologyEulerCharacteristic.coefficientEulerCharacteristic p S.X₃ := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨N₁, h₁⟩ := Quasicoherent.CohomologyBound.compactSeparated_quasicoherent_cohomology_bounded (Coefficient.ModulePresheaf.schemeCoefficientMap p) S.X₁
  obtain ⟨N₂, h₂⟩ := Quasicoherent.CohomologyBound.compactSeparated_quasicoherent_cohomology_bounded (Coefficient.ModulePresheaf.schemeCoefficientMap p) S.X₂
  obtain ⟨N₃, h₃⟩ := Quasicoherent.CohomologyBound.compactSeparated_quasicoherent_cohomology_bounded (Coefficient.ModulePresheaf.schemeCoefficientMap p) S.X₃
  exact Bounded.CohomologyEulerAdditivity.coefficientEulerCharacteristic_shortExact_of_bounded p hS
    (CoherentCohomology.proper_coherent_cohomologyFinite p S.X₁)
    (CoherentCohomology.proper_coherent_cohomologyFinite p S.X₂)
    (CoherentCohomology.proper_coherent_cohomologyFinite p S.X₃)
    (max N₁ (max N₂ N₃))
    (fun q hq => h₁ q (by omega)) (fun q hq => h₂ q (by omega)) (fun q hq => h₃ q (by omega))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.CohomologyEulerAdditivity
