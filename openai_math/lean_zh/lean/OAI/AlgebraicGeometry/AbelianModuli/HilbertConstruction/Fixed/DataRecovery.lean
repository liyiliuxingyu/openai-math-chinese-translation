import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Fixed.UniversalRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 数据的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 阿贝尔数据之间的相等关系保持群结构。将这一结论用于
表示等价，即可对每个原生阿贝尔数据恢复泛族，
无须另加相容性假设。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

section Equality
variable {S : Scheme.{u}} {g : ℕ}

def Abelian.Schemes.AbelianScheme.eqSchemeIso {A B : Abelian.Schemes.AbelianScheme g S} (h : A = B) : A.scheme ≅ B.scheme :=
  eqToIso (congrArg Abelian.Schemes.AbelianScheme.scheme h)

instance Abelian.Schemes.AbelianScheme.eqSchemeIso_isMonHom {A B : Abelian.Schemes.AbelianScheme g S} (h : A = B) :
    IsMonHom (Abelian.Schemes.AbelianScheme.eqSchemeIso h).hom := by
  subst B
  exact inferInstanceAs (IsMonHom (𝟙 A.scheme))

end Equality

variable (S : Scheme.{u}) [IsNoetherian S] (n : ℕ) (P : Polynomial ℚ) (g : ℕ) (Pm Pi : Polynomial ℚ)
variable {T : Over S} (D : FixedDimension.PointData.FixedDimensionHilbertAbelianData S n P g Pm Pi T)

def Fixed.DataRecovery.fixedDimensionHilbertAbelianDataFamilyIso :
    ((FixedDimension.AbelianParameters.fixedDimensionHilbertUniversalAbelianScheme S n P g Pm Pi).pullback
      ((FixedDimension.PointData.fixedDimensionHilbertAbelianNativePointEquiv S n P g Pm Pi T).symm D).left).scheme ≅
        (D.abelianScheme S n P g Pm Pi).scheme :=
  Fixed.UniversalRecovery.fixedDimensionHilbertAbelianPointFamilyIso S n P g Pm Pi
    ((FixedDimension.PointData.fixedDimensionHilbertAbelianNativePointEquiv S n P g Pm Pi T).symm D) ≪≫
      Abelian.Schemes.AbelianScheme.eqSchemeIso
        (congrArg (fun E : FixedDimension.PointData.FixedDimensionHilbertAbelianData S n P g Pm Pi T =>
          E.abelianScheme S n P g Pm Pi)
          ((FixedDimension.PointData.fixedDimensionHilbertAbelianNativePointEquiv S n P g Pm Pi T).apply_symm_apply D))

instance Fixed.DataRecovery.fixedDimensionHilbertAbelianDataFamilyIso_isMonHom :
    IsMonHom (Fixed.DataRecovery.fixedDimensionHilbertAbelianDataFamilyIso S n P g Pm Pi D).hom := by
  dsimp only [Fixed.DataRecovery.fixedDimensionHilbertAbelianDataFamilyIso, Iso.trans_hom]
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
