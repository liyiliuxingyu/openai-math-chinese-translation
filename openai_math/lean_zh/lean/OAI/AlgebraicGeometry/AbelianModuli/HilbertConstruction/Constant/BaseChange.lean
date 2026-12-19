import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Iff
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.BaseChange

noncomputable section

/-! 常概形的任意基变换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S S' : Scheme.{u}}

/-- 取值于集合范畴的局部常值标号函子。 -/
def constantSetFunctor (S : Scheme.{u}) (I : Type u) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := LocallyConstant T.unop.left I
  map f := TypeCat.ofHom (LocallyConstant.comap ⟨f.unop.left, f.unop.left.continuous⟩)
  map_id T := by
    ext c x
    rfl
  map_comp f h := by
    ext c x
    rfl

/-- 各底概形的不交并表示局部常值标号函子。 -/
def constantSetRepresentable (S : Scheme.{u}) (I : Type u) :
    (constantSetFunctor S I).RepresentableBy (ConstantScheme.Iff.constantScheme S I) where
  homEquiv := ConstantScheme.Iff.constantSchemePointsEquiv S I _
  homEquiv_comp h t := by
    apply LocallyConstant.ext
    intro x
    rfl

/-- 常概形的拉回仍表示局部常值标号。 -/
def constantSetPullbackRepresentable (f : S' ⟶ S) (I : Type u) :
    (constantSetFunctor S' I).RepresentableBy ((Over.pullback f).obj (ConstantScheme.Iff.constantScheme S I)) where
  homEquiv {T} := ((Over.mapPullbackAdj f).homEquiv T (ConstantScheme.Iff.constantScheme S I)).symm.trans
    (ConstantScheme.Iff.constantSchemePointsEquiv S I ((Over.map f).obj T))
  homEquiv_comp h t := by
    apply LocallyConstant.ext
    intro x
    rfl

/-- 常概形的构造与底概形的任意变换可交换。 -/
def constantSchemeBaseChangeIso (f : S' ⟶ S) (I : Type u) :
    ConstantScheme.Iff.constantScheme S' I ≅ (Over.pullback f).obj (ConstantScheme.Iff.constantScheme S I) :=
  (constantSetRepresentable S' I).uniqueUpToIso (constantSetPullbackRepresentable f I)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.BaseChange
