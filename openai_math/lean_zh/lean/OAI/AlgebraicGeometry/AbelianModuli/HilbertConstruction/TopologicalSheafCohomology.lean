/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/FlasqueCohomology.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FlasqueSheafCohomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.DerivedGlobalSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 拓扑空间上的层上同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafCohomology.IntrinsicCech

noncomputable section

/-! 用于实际的上同调、松层的无环性和导出整体截面的原有拓扑层接口。 -/

open _root_.CategoryTheory _root_.TopologicalSpace
universe u
variable {X : TopCat.{u}}

abbrev toSiteSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := F

abbrev H (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) : Type u :=
  (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n).obj (toSiteSheaf F)

abbrev H.map {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (n : ℕ) :
    IntrinsicCech.H F n →+ IntrinsicCech.H G n := CategoryTheory.Sheaf.H.map f n

abbrev H.equiv₀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IntrinsicCech.H F 0 ≃+ F.obj.obj (Opposite.op ⊤) :=
  CategoryTheory.Sheaf.H.equiv₀ F Limits.isTerminalTop

abbrev globalSectionsFunctor (X : TopCat.{u}) :=
  HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X

instance injectiveSheaf_flasque (F : TopCat.Sheaf AddCommGrpCat.{u} X) [hF : Injective F] :
    TopCat.Sheaf.IsFlasque F :=
  @InjectiveSheafFlasqueness.ZariskiCohomology.FlasqueAcyclicity.injectiveSheaf_isFlasque X F hF

instance flasqueSheaf_positiveCohomology_subsingleton
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [hF : TopCat.Sheaf.IsFlasque F] (n : ℕ) :
    Subsingleton (IntrinsicCech.H F (n + 1)) :=
  @FlasqueSheafCohomology.ZariskiCohomology.FlasqueAcyclicity.flasqueSheaf_H_succ_subsingleton X F hF n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafCohomology.IntrinsicCech
