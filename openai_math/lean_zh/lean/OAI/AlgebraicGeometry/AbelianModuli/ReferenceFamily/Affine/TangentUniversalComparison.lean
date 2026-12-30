import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.TangentClassifyingMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 切向泛性质的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily

noncomputable section

/-! 由实际切向测试分类的族是原仿射测试族的实际拉回。
通过已证的拉回与复合的相容同构，
这一比较保留所有 PEL 结构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {E K : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Field K]
    {s N : ℕ} {P : Datum.RankThreePELDatum E s} {iota : E →+* K}
    (M : Models.FinePELModel P iota N) (κ : K →+* ℂ)
    (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (f : EtaleSplittingAt.EtaleSplitting.affineOver ℂ R ⟶ M.complexFiber κ)

def Models.FinePELModel.affineTangentUniversalComparison (d : Derivation ℂ R ℂ) :
    PEL.Objects.PELIso (M.universal.pullback (M.affineTangentClassifyingMap κ R f d))
      ((M.complexTestFamily κ f).pullback (Complex.BaseMaps.complexBaseRestrictionMap κ (Affine.BaseTangentTests.affineBaseTangentTest ℂ R d))) := by
  unfold Models.FinePELModel.affineTangentClassifyingMap
  rw [Models.FinePELModel.complexFamilyBaseMap_comp]
  exact PEL.Objects.PELIso.pullbackComp M.universal (M.complexFamilyBaseMap κ f)
    (Complex.BaseMaps.complexBaseRestrictionMap κ (Affine.BaseTangentTests.affineBaseTangentTest ℂ R d))

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
