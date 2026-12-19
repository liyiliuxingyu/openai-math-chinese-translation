/-
源自 AINTLIB，路径如下
  projects/ModularCurves/ModularCurves/ForMathlib/SheafCechInjectiveBicomplex.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FlasqueIntrinsicCechExactness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 内射双复形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.InjectiveBicomplex.IntrinsicCech

noncomputable section

/-!
# 内射消解的 Čech 双复形

对内射消解的每一项应用 mathlib 的原生 Čech 复形函子。所得
双复形的每一行在一次处正合。这为一次处的全复形比较
提供了水平方向的条件。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

variable {X : TopCat.{u}}
variable {ι : Type u} (U : ι → Opens X)

theorem piMap_zero {β : Type u} (F G : β → AddCommGrpCat.{u}) :
    Limits.Pi.map (fun i ↦ (0 : F i ⟶ G i)) = 0 := by
  refine Pi.hom_ext _ _ fun i ↦ ?_
  rw [Pi.map_π, comp_zero, zero_comp]

/-- 原生 Čech 复形函子保持零态射。 -/
noncomputable instance cechComplexFunctor_preservesZeroMorphisms :
    (cechComplexFunctor (A := AddCommGrpCat.{u}) U).PreservesZeroMorphisms := by
  constructor
  intro F G
  apply HomologicalComplex.Hom.ext
  funext p
  change Limits.Pi.map (fun _ ↦ 0) = 0
  apply piMap_zero

/-- 从预层限制到层的原生 Čech 复形函子。 -/
noncomputable def cechSheafComplexFunctor :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      CochainComplex AddCommGrpCat.{u} ℕ :=
  CategoryTheory.sheafToPresheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    cechComplexFunctor U

noncomputable instance cechSheafComplexFunctor_preservesZeroMorphisms :
    (cechSheafComplexFunctor U).PreservesZeroMorphisms := by
  let : (CategoryTheory.sheafToPresheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{u}).PreservesZeroMorphisms :=
    Functor.FullyFaithful.preservesZeroMorphisms _
      (CategoryTheory.fullyFaithfulSheafToPresheaf _ _)
  change (CategoryTheory.sheafToPresheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    cechComplexFunctor U).PreservesZeroMorphisms
  infer_instance

/-- 对层的上链复形的每一项取原生 Čech 复形，得到
一个 Čech 双复形。其外指标为原来的上链次数，内指标为
Čech 次数。 -/
noncomputable def cechBicomplex
    (K : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ) :
    HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ) :=
  ((cechSheafComplexFunctor U).mapHomologicalComplex (.up ℕ)).obj K

/-- 与层的所选内射消解相伴的 Čech 双复形。 -/
noncomputable def cechInjectiveResolutionBicomplex
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ) :=
  cechBicomplex U (injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)).cocomplex

/-- 所选内射消解之间的上链映射诱导相应
Čech 双复形之间的映射。 -/
noncomputable def cechInjectiveResolutionBicomplexMap
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (phi : (injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)).cocomplex ⟶
      (injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf G)).cocomplex) :
    cechInjectiveResolutionBicomplex U F ⟶
      cechInjectiveResolutionBicomplex U G :=
  ((cechSheafComplexFunctor U).mapHomologicalComplex (.up ℕ)).map phi

@[simp]
theorem cechInjectiveResolutionBicomplexMap_f_f
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (phi : (injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)).cocomplex ⟶
      (injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf G)).cocomplex) (q p : ℕ) :
    ((cechInjectiveResolutionBicomplexMap U phi).f q).f p =
      ((cechComplexFunctor U).map (phi.f q).hom).f p :=
  rfl

@[simp]
theorem cechInjectiveResolutionBicomplex_X
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (q : ℕ) :
    (cechInjectiveResolutionBicomplex U F).X q =
      (cechComplexFunctor U).obj
        ((injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)).cocomplex.X q).obj :=
  rfl

@[simp]
theorem cechInjectiveResolutionBicomplex_d_f
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (q q' p : ℕ) :
    ((cechInjectiveResolutionBicomplex U F).d q q').f p =
      ((cechComplexFunctor U).map
        ((injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)).cocomplex.d q q').hom).f p :=
  rfl

/-- 对于确实覆盖全空间的开覆盖，内射消解的 Čech 双复形的每一行
在一次处都正合。 -/
theorem cechInjectiveResolutionBicomplex_row_exactAt_one
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hU : ⨆ i, U i = ⊤) (q : ℕ) :
    ((cechInjectiveResolutionBicomplex U F).X q).ExactAt 1 := by
  let I := injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)
  let : TopCat.Sheaf.IsFlasque (I.cocomplex.X q) :=
    @TopologicalSheafCohomology.IntrinsicCech.injectiveSheaf_flasque X (I.cocomplex.X q) (I.injective q)
  change ((cechComplexFunctor U).obj (I.cocomplex.X q).obj).ExactAt 1
  exact FlasqueIntrinsicCechExactness.IntrinsicCech.cechComplex_exactAt_one_of_isFlasque (I.cocomplex.X q) U hU

/-- 每个内射项的 Čech 复形在所有正的水平次数处都正合。 -/
theorem cechInjectiveResolutionBicomplex_row_exactAt_succ
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hU : ⨆ i, U i = ⊤) (q n : ℕ) :
    ((cechInjectiveResolutionBicomplex U F).X q).ExactAt (n + 1) := by
  let I := injectiveResolution (TopologicalSheafCohomology.IntrinsicCech.toSiteSheaf F)
  let : TopCat.Sheaf.IsFlasque (I.cocomplex.X q) :=
    @TopologicalSheafCohomology.IntrinsicCech.injectiveSheaf_flasque X (I.cocomplex.X q) (I.injective q)
  exact FlasqueIntrinsicCechExactness.IntrinsicCech.cechComplex_exactAt_succ_of_isFlasque (I.cocomplex.X q) U hU n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.InjectiveBicomplex.IntrinsicCech
