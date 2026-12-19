import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyOpenGluing
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Over
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的层条件 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverSheaf

noncomputable section

/-! 嵌入平坦族在底概形开覆盖的预筛上的层条件。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (P T : Over S) (C : Scheme.OpenCover.{u} T.left)

/-- 嵌入平坦族在底概形的每个小开覆盖上都满足层条件。 -/
theorem embeddedFlatFamily_isSheafFor_cover :
    Presieve.IsSheafFor (FamilyFunctor.embeddedFlatFamilyFunctor P)
      (Presieve.ofArrows (FamilyOpenCover.overOpenCoverObject T C) (FamilyOpenCover.overOpenCoverMap T C)) := by
  apply (Presieve.isSheafFor_arrows_iff (FamilyFunctor.embeddedFlatFamilyFunctor P) (FamilyOpenCover.overOpenCoverMap T C)).mpr
  intro F hF
  let D : FamilyMatching.EmbeddedFamilyMatchingData P T C :=
    { family := F
      compatible i j f h w := hF i j _ f h w }
  exact D.existsUnique_glue

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverSheaf
