import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Algebra
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes

noncomputable section

/-!
本文件为 HilbertConstruction 提供阿贝尔概形的具体基础构造。阿贝尔概形是
固有、光滑且纤维几何连通的交换群概形。
这里固定相对维数。本文件不引入任何模问题的可表示性假设，
也不导入用作占位符的命题陈述。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

/-- `S` 上相对维数为 `g` 的阿贝尔概形。 -/
structure AbelianScheme (g : ℕ) (S : Scheme.{u}) where
  scheme : Over S
  group : GrpObj scheme
  commutative : IsCommMonObj scheme
  proper : IsProper scheme.hom
  smoothDimension : SmoothOfRelativeDimension g scheme.hom
  connected : GeometricallyConnected scheme.hom

attribute [instance] AbelianScheme.group AbelianScheme.commutative
  AbelianScheme.proper AbelianScheme.smoothDimension AbelianScheme.connected

namespace AbelianScheme

variable {g : ℕ} {S T : Scheme.{u}}

instance (A : AbelianScheme g S) : Smooth A.scheme.hom :=
  SmoothOfRelativeDimension.smooth g A.scheme.hom

/-- 沿基概形间任意态射对阿贝尔概形作基变换。 -/
def pullback (A : AbelianScheme g S) (f : T ⟶ S) : AbelianScheme g T where
  scheme := (Over.pullback f).obj A.scheme
  group := Functor.grpObjObj
  commutative := inferInstance
  proper := inferInstanceAs (IsProper (Limits.pullback.snd A.scheme.hom f))
  smoothDimension := by
    have h := smoothOfRelativeDimension_isStableUnderBaseChange (n := g)
    exact h.of_isPullback (IsPullback.of_hasPullback A.scheme.hom f) A.smoothDimension
  connected := inferInstanceAs
    (GeometricallyConnected (Limits.pullback.snd A.scheme.hom f))

/-- 阿贝尔概形以其基底上的测试概形为值的点。 -/
abbrev Points (A : AbelianScheme g S) (T : Over S) := T ⟶ A.scheme

instance (A : AbelianScheme g S) (T : Over S) : CommGroup (A.Points T) :=
  CategoryTheory.Hom.commGroup

/-- 点的拉回就是在原态射之前复合测试概形间的态射。 -/
def pointsPullback (A : AbelianScheme g S) {T₁ T₂ : Over S} (f : T₁ ⟶ T₂) :
    A.Points T₂ →* A.Points T₁ :=
  ((yonedaGrpObj A.scheme).map f.op).hom

@[simp]
theorem pointsPullback_apply (A : AbelianScheme g S) {T₁ T₂ : Over S}
    (f : T₁ ⟶ T₂) (x : A.Points T₂) :
    A.pointsPullback f x = f ≫ x := rfl

/-- 乘 `N` 映射的核所成的点子群。 -/
def torsionPoints (A : AbelianScheme g S) (N : ℕ) (T : Over S) :
    Subgroup (A.Points T) :=
  (powMonoidHom N).ker

@[simp]
theorem mem_torsionPoints (A : AbelianScheme g S) (N : ℕ) (T : Over S)
    (x : A.Points T) : x ∈ A.torsionPoints N T ↔ x ^ N = 1 := Iff.rfl

/-- 挠点的基变换。 -/
def torsionPullback (A : AbelianScheme g S) (N : ℕ)
    {T₁ T₂ : Over S} (f : T₁ ⟶ T₂) :
    A.torsionPoints N T₂ →* A.torsionPoints N T₁ where
  toFun x := ⟨A.pointsPullback f x, by
    change (A.pointsPullback f x) ^ N = 1
    rw [← map_pow, (A.mem_torsionPoints N T₂ x).mp x.property, map_one]⟩
  map_one' := Subtype.ext (map_one (A.pointsPullback f))
  map_mul' x y := Subtype.ext (map_mul (A.pointsPullback f) x.val y.val)

/-- 以群为值的 `N`-挠点函子。 -/
def torsionFunctor (A : AbelianScheme g S) (N : ℕ) :
    (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (A.torsionPoints N T.unop)
  map f := GrpCat.ofHom (A.torsionPullback N f.unop)
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact Category.id_comp x.val
  map_comp f h := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact Category.assoc _ _ x.val

/-- 有限常群概形 `(ℤ/Nℤ)^(2g)` 的截面。
采用局部常值函数便允许测试概形不连通。 -/
def constantLevelFunctor (g N : ℕ) (S : Scheme.{u}) :
    (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of
    (LocallyConstant T.unop.left (Multiplicative (Fin (2 * g) → ZMod N)))
  map f := GrpCat.ofHom
    (LocallyConstant.comapMonoidHom ⟨f.unop.left, f.unop.left.continuous⟩)
  map_id T := by
    ext x t
    rfl
  map_comp f h := by
    ext x t
    rfl

/-- 有序全水平结构，通过常群概形和 `A[N]` 的点函子
在所有测试概形上表述。 -/
def FullLevel (A : AbelianScheme g S) (N : ℕ) :=
  constantLevelFunctor g N S ≅ A.torsionFunctor N

end AbelianScheme

/-- 作任意基变换后，水平数可逆的条件仍然成立。 -/
theorem level_unit_under_base_change {S T : Scheme.{u}} (f : T ⟶ S)
    (N : ℕ) (hN : IsUnit (N : Γ(S, ⊤))) : IsUnit (N : Γ(T, ⊤)) := by
  simpa using hN.map f.appTop.hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
