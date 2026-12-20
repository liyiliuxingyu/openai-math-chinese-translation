import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.Sections
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Relative.GrassmannianProjectivity
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.GrassmannianRepresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterScheme

noncomputable section

/-!
HilbertConstruction 使用的整体射影 Grassmann 参数概形。这里复用 Presentations 中
关于坐标图、粘合、Plücker 构造和商分类的构造性结果，
既不导入也不假设 Presentations 中的 Hilbert 可表示性命题。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.GrassmannianRepresentation.Grassmannian

universe u

variable {ι ν : Type u} [Fintype ι] [DecidableEq ι]

/-- 参数化以 `ν` 为指标的坐标模的秩为 `card ι` 的商的具体概形。 -/
def grassmannParameterScheme (S : Scheme.{u}) : Over S :=
  HilbertScheme.Presentations.Grassmannian.Gluing.grassmannianOver (ι := ι) (ν := ν) S

/-- 它在基底上的有限 Plücker 坐标射影空间。 -/
def grassmannParameterProjectiveSpace (S : Scheme.{u}) : Over S :=
  Over.mk (HilbertScheme.Presentations.Relative.GrassmannianProjectivity.PolynomialProjective.relativeProjectiveSpaceProjection (ι → ν) S)

/-- 作为基底上态射的具体 Plücker 闭嵌入。 -/
def grassmannParameterEmbedding (S : Scheme.{u}) :
    grassmannParameterScheme (ι := ι) (ν := ν) S ⟶ grassmannParameterProjectiveSpace (ι := ι) (ν := ν) S :=
  Over.homMk (HilbertScheme.Presentations.Relative.GrassmannianProjectivity.Grassmannian.relativeGrassmannianPluckerEmbedding S) (HilbertScheme.Presentations.Relative.GrassmannianProjectivity.Grassmannian.relativeGrassmannianPluckerEmbedding_over S)

instance grassmannParameterEmbedding_isClosedImmersion (S : Scheme.{u}) :
    IsClosedImmersion (grassmannParameterEmbedding (ι := ι) (ν := ν) S).left :=
  HilbertScheme.Presentations.Relative.GrassmannianProjectivity.Grassmannian.relativeGrassmannianPluckerEmbedding_isClosedImmersion S

/-- 环境坐标有限时，Grassmann 概形在其基底上是固有的。 -/
instance grassmannParameterScheme_proper (S : Scheme.{u}) [Finite ν] :
    IsProper (grassmannParameterScheme (ι := ι) (ν := ν) S).hom :=
  HilbertScheme.Presentations.Grassmannian.BaseChange.grassmannianStructureMap_proper S

/-- 参数概形与任意基变换可交换。 -/
theorem grassmannParameterScheme_baseChange {S T : Scheme.{u}} (f : T ⟶ S) :
    IsPullback (HilbertScheme.Presentations.Grassmannian.BaseMap.grassmannianBaseMap (ι := ι) (ν := ν) f)
      (grassmannParameterScheme (ι := ι) (ν := ν) T).hom
      (grassmannParameterScheme (ι := ι) (ν := ν) S).hom f :=
  HilbertScheme.Presentations.Grassmannian.BaseChange.grassmannianBaseMap_isPullback f

variable [Fintype ν] [DecidableEq ν] {S : Scheme.{u}} (A : CommRingCat.{u}) (f : Spec A ⟶ S)

/-- 任意基底上的每个仿射测试对象都由其相应的有限生成投射商模分类。 -/
def grassmannParameterAffinePointEquiv :
    Module.Grassmannian A (ν → A) (Fintype.card ι) ≃
      (Over.mk f ⟶ grassmannParameterScheme (ι := ι) (ν := ν) S) :=
  (HilbertScheme.Presentations.Affine.GrassmannianRepresentation.Grassmannian.affineGrassmannianPointEquiv (ι := ι) (ν := ν) A).trans
    (Cartesian.Sections.cartesianSectionHomEquiv (grassmannParameterScheme_baseChange (ι := ι) (ν := ν) f))

/-- 给定的商唯一确定一个到整体参数概形的态射。 -/
theorem grassmannParameter_existsUnique_classifyingMap
    (N : Module.Grassmannian A (ν → A) (Fintype.card ι)) :
    ∃! g : Over.mk f ⟶ grassmannParameterScheme (ι := ι) (ν := ν) S,
      (grassmannParameterAffinePointEquiv (ι := ι) (ν := ν) A f).symm g = N := by
  let e := grassmannParameterAffinePointEquiv (ι := ι) (ν := ν) A f
  refine ⟨e N, e.symm_apply_apply N, ?_⟩
  intro g hg
  exact e.symm.injective (hg.trans (e.symm_apply_apply N).symm)

/-- 分类态射是系数环上的商映射再接基变换所得的复合。 -/
theorem grassmannParameterAffinePointEquiv_left
    (N : Module.Grassmannian A (ν → A) (Fintype.card ι)) :
    (grassmannParameterAffinePointEquiv (ι := ι) (ν := ν) A f N).left =
      HilbertScheme.Presentations.Affine.QuotientClassifyingMap.Grassmannian.quotientClassifyingMap A N ≫ HilbertScheme.Presentations.Grassmannian.BaseMap.grassmannianBaseMap f := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterScheme
