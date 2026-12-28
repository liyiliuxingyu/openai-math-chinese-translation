import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 挠点概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 表示阿贝尔概形的挠点的具体概形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g : ℕ} {S : Scheme.{u}}

/-- 阿贝尔概形上的乘自然数映射。 -/
def Abelian.Schemes.AbelianScheme.multiplication (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) : A.scheme ⟶ A.scheme :=
  (𝟙 A.scheme : A.Points A.scheme) ^ N

@[simp]
theorem Abelian.Schemes.AbelianScheme.comp_multiplication (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) {T : Over S}
    (x : A.Points T) : x ≫ A.multiplication N = x ^ N := by
  simp only [Abelian.Schemes.AbelianScheme.multiplication, MonObj.comp_pow, Category.comp_id]

theorem Abelian.Schemes.AbelianScheme.one_point_left (A : Abelian.Schemes.AbelianScheme g S) (T : Over S) :
    (1 : A.Points T).left = T.hom ≫ η[A.scheme].left := rfl

/-- 挠点条件就是概形意义下的零纤维方程。 -/
theorem Abelian.Schemes.AbelianScheme.torsion_condition_iff (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) (T : Over S)
    (x : A.Points T) :
    x.left ≫ (A.multiplication N).left = T.hom ≫ η[A.scheme].left ↔ x ^ N = 1 := by
  rw [← A.comp_multiplication N x]
  constructor
  · intro w
    exact Over.OverMorphism.ext w
  · intro w
    exact congrArg (fun a : A.Points T => a.left) w

/-- 乘 `N` 映射的零纤维及其到基底的映射。 -/
def Abelian.Schemes.AbelianScheme.torsionScheme (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) : Over S :=
  Over.mk (pullback.snd (A.multiplication N).left η[A.scheme].left)

/-- 挠点概形到原阿贝尔概形的包含映射。 -/
def Abelian.Schemes.AbelianScheme.torsionInclusion (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) : A.torsionScheme N ⟶ A.scheme :=
  Over.homMk (pullback.fst (A.multiplication N).left η[A.scheme].left) (by
    have hn := (A.multiplication N).w
    have hz := η[A.scheme].w
    change η[A.scheme].left ≫ A.scheme.hom = 𝟙 S at hz
    calc
      _ = pullback.fst (A.multiplication N).left η[A.scheme].left ≫
          (A.multiplication N).left ≫ A.scheme.hom := congrArg (fun a => _ ≫ a) hn.symm
      _ = pullback.snd (A.multiplication N).left η[A.scheme].left ≫
          η[A.scheme].left ≫ A.scheme.hom := pullback.condition_assoc A.scheme.hom
      _ = _ := (congrArg (fun a =>
        pullback.snd (A.multiplication N).left η[A.scheme].left ≫ a) hz).trans
          (Category.comp_id _))

/-- 乘法映射是固有的，因为它的源和目标在基底上都是固有的。 -/
instance Abelian.Schemes.AbelianScheme.multiplication_proper (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    IsProper (A.multiplication N).left := by
  have : IsProper ((A.multiplication N).left ≫ A.scheme.hom) := by
    rw [(A.multiplication N).w]
    infer_instance
  exact IsProper.of_comp _ A.scheme.hom

/-- `N` 挠点的概形在基底上是固有的。 -/
instance Abelian.Schemes.AbelianScheme.torsionScheme_proper (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    IsProper (A.torsionScheme N).hom :=
  inferInstanceAs (IsProper (pullback.snd (A.multiplication N).left η[A.scheme].left))

/-- 零纤维的万有点被 `N` 零化。 -/
theorem Abelian.Schemes.AbelianScheme.torsionInclusion_pow (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    A.torsionInclusion N ^ N = 1 :=
  (A.torsion_condition_iff N (A.torsionScheme N) (A.torsionInclusion N)).mp
    pullback.condition

/-- 以零纤维为目标的态射恰好对应于挠点。 -/
def Abelian.Schemes.AbelianScheme.torsionSchemePointsEquiv (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) (T : Over S) :
    (T ⟶ A.torsionScheme N) ≃ A.torsionPoints N T where
  toFun t := ⟨t ≫ A.torsionInclusion N, by
    change (t ≫ A.torsionInclusion N) ^ N = 1
    rw [← MonObj.comp_pow, A.torsionInclusion_pow, MonObj.comp_one]⟩
  invFun x := Over.homMk
    (pullback.lift x.val.left T.hom ((A.torsion_condition_iff N T x.val).mpr x.property))
    (pullback.lift_snd _ _ _)
  left_inv t := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans t.w.symm
  right_inv x := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

/-- 具体的挠点概形表示此前定义的挠点函子。 -/
def Abelian.Schemes.AbelianScheme.torsionRepresentable (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    (A.torsionFunctor N ⋙ forget GrpCat).RepresentableBy (A.torsionScheme N) where
  homEquiv := A.torsionSchemePointsEquiv N _
  homEquiv_comp h t := by
    apply Subtype.ext
    exact Category.assoc h t (A.torsionInclusion N)

/-- 由表示得到的群运算使零纤维成为群概形。 -/
instance Abelian.Schemes.AbelianScheme.torsionScheme_group (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    GrpObj (A.torsionScheme N) :=
  GrpObj.ofRepresentableBy (A.torsionScheme N) (A.torsionFunctor N) (A.torsionRepresentable N)

/-- 表示等价保持点集上的群结构。 -/
def Abelian.Schemes.AbelianScheme.torsionSchemeYonedaIso (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    yonedaGrpObj (A.torsionScheme N) ≅ A.torsionFunctor N :=
  yonedaGrpObjIsoOfRepresentableBy (A.torsionScheme N) (A.torsionFunctor N)
    (A.torsionRepresentable N)

/-- 由表示得到的挠点群概形是交换的。 -/
instance Abelian.Schemes.AbelianScheme.torsionScheme_commutative (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    IsCommMonObj (A.torsionScheme N) := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro T
  refine ⟨⟨fun x y => ?_⟩⟩
  apply (A.torsionSchemePointsEquiv N T).injective
  exact (((A.torsionSchemeYonedaIso N).hom.app (.op T)).hom.map_mul x y).trans
    ((mul_comm (A.torsionSchemePointsEquiv N T x) (A.torsionSchemePointsEquiv N T y)).trans
      (((A.torsionSchemeYonedaIso N).hom.app (.op T)).hom.map_mul y x).symm)

/-- 阿贝尔概形的单位截面是闭浸入。 -/
instance Abelian.Schemes.AbelianScheme.unit_closedImmersion (A : Abelian.Schemes.AbelianScheme g S) :
    IsClosedImmersion η[A.scheme].left := by
  have : IsClosedImmersion (η[A.scheme].left ≫ A.scheme.hom) := by
    rw [η[A.scheme].w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp _ A.scheme.hom

/-- 挠点群概形是阿贝尔概形的闭子概形。 -/
instance Abelian.Schemes.AbelianScheme.torsionInclusion_closedImmersion (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) :
    IsClosedImmersion (A.torsionInclusion N).left :=
  inferInstanceAs (IsClosedImmersion (pullback.fst (A.multiplication N).left η[A.scheme].left))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
