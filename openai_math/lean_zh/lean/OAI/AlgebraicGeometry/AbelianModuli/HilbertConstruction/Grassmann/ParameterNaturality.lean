import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterNaturality

noncomputable section

/-! 整体 Grassmann 分类关于任意系数变换的自然性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {ι ν : Type u} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
  {S : Scheme.{u}} (A B : CommRingCat.{u}) (φ : A →+* B) (f : Spec A ⟶ S)

/-- 对商扩张系数，由对相应的概形分类态射作前复合来表示。 -/
theorem grassmannParameterAffinePointEquiv_naturality
    (N : Module.Grassmannian A (ν → A) (Fintype.card ι)) :
    (ParameterScheme.grassmannParameterAffinePointEquiv (ι := ι) (ν := ν) B
      (Spec.map (CommRingCat.ofHom φ) ≫ f) (HilbertScheme.Presentations.Coordinate.GrassmannianBaseChange.Grassmannian.coordinateGrassmannianMap φ N)).left =
      Spec.map (CommRingCat.ofHom φ) ≫ (ParameterScheme.grassmannParameterAffinePointEquiv A f N).left := by
  rw [ParameterScheme.grassmannParameterAffinePointEquiv_left, ParameterScheme.grassmannParameterAffinePointEquiv_left,
    HilbertScheme.Presentations.Grassmannian.BaseMap.grassmannianBaseMap_comp, ← Category.assoc, HilbertScheme.Presentations.Quotient.ClassifyingNaturality.Grassmannian.quotientClassifyingMap_natural, Category.assoc]
  rfl

/-- 自然性等式是所选基概形上态射之间的等式。 -/
theorem grassmannParameter_classifying_naturality
    (N : Module.Grassmannian A (ν → A) (Fintype.card ι)) :
    ParameterScheme.grassmannParameterAffinePointEquiv (ι := ι) (ν := ν) B
      (Spec.map (CommRingCat.ofHom φ) ≫ f) (HilbertScheme.Presentations.Coordinate.GrassmannianBaseChange.Grassmannian.coordinateGrassmannianMap φ N) =
    (Over.homMk (Spec.map (CommRingCat.ofHom φ)) rfl :
      Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ f) ⟶ Over.mk f) ≫
        ParameterScheme.grassmannParameterAffinePointEquiv A f N :=
  Over.OverMorphism.ext (grassmannParameterAffinePointEquiv_naturality A B φ f N)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterNaturality
