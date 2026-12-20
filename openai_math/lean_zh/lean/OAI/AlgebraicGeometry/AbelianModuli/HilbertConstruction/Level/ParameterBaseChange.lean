import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Parameters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 显式给出的水平变换标号与几何基变换的相容性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {S S' : Scheme.{u}} {G H : Type v} [Group G] [Group H]

/-- 两个常值群函子间同构的基变换。 -/
def Level.ParameterBaseChange.constantGroupIsoPullback (e : Constant.GroupMaps.constantGroupFunctor S G ≅ Constant.GroupMaps.constantGroupFunctor S H)
    (f : S' ⟶ S) : Constant.GroupMaps.constantGroupFunctor S' G ≅ Constant.GroupMaps.constantGroupFunctor S' H :=
  Functor.isoWhiskerLeft (Over.map f).op e

/-- 标号同构作为基底上的局部常值函数拉回。 -/
theorem Level.ParameterBaseChange.constantGroupIsoLabels_pullback [Finite G]
    (e : Constant.GroupMaps.constantGroupFunctor S G ≅ Constant.GroupMaps.constantGroupFunctor S H) (f : S' ⟶ S) :
    Constant.GroupIsomorphisms.constantGroupIsoLabels (Level.ParameterBaseChange.constantGroupIsoPullback e f) =
      (Constant.GroupIsomorphisms.constantGroupIsoLabels e).comap ⟨f, f.continuous⟩ := by
  apply LocallyConstant.ext
  intro s
  apply MulEquiv.ext
  intro g
  exact Constant.GroupMaps.constantGroupMap_apply e.hom ((Over.map f).obj (Over.mk (𝟙 S')))
    (LocallyConstant.const S' g) s

variable {g N : ℕ} {A : Abelian.Schemes.AbelianScheme g S}

/-- 先变换水平结构再拉回，与把两个水平结构都拉回所得的结果一致。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.changeEquiv_pullback (base level : A.FullLevel N) (f : S' ⟶ S) :
    (base.pullback f).changeEquiv (level.pullback f) =
      Level.ParameterBaseChange.constantGroupIsoPullback (base.changeEquiv level) f := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  let e := (A.torsionBaseChangeIso f N).app T
  change (level.hom.app (.op ((Over.map f).obj T.unop)) ≫ e.inv) ≫
      (e.hom ≫ base.inv.app (.op ((Over.map f).obj T.unop))) =
    level.hom.app (.op ((Over.map f).obj T.unop)) ≫
      base.inv.app (.op ((Over.map f).obj T.unop))
  exact (Category.assoc _ _ _).trans
    (congrArg (fun a => level.hom.app (.op ((Over.map f).obj T.unop)) ≫ a)
      (e.inv_hom_id_assoc _))

/-- 水平变换的局部常值参数与任意基变换可交换。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.labelsEquiv_pullback [NeZero N] (base level : A.FullLevel N) (f : S' ⟶ S) :
    (base.pullback f).labelsEquiv (level.pullback f) =
      (base.labelsEquiv level).comap ⟨f, f.continuous⟩ :=
  (congrArg Constant.GroupIsomorphisms.constantGroupIsoLabels (Abelian.Schemes.AbelianScheme.FullLevel.changeEquiv_pullback base level f)).trans
    (Level.ParameterBaseChange.constantGroupIsoLabels_pullback (base.changeEquiv level) f)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
