import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.PicardSections
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Picard 包含映射的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 层化后，齐性 Picard 截面嵌入相对 Picard 截面中。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Abelian.Schemes.AbelianScheme.homogeneousPicardSectionInclusion_injective
    {S : Scheme.{u}} {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S) (T : Over S) :
    Function.Injective (A.homogeneousPicardSectionInclusion T) := by
  have hm : Mono A.homogeneousPicardInclusion := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    exact (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective
  have hs : Mono A.homogeneousPicardSheafInclusion :=
    (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map_mono A.homogeneousPicardInclusion
  have hp : Mono A.homogeneousPicardSheafInclusion.hom :=
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map_mono A.homogeneousPicardSheafInclusion
  exact CategoryTheory.injective_of_mono (A.homogeneousPicardSheafInclusion.hom.app (.op T))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
