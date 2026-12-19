import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Picard
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.Data

noncomputable section

/-!
说明带有规范化庞加莱数据的对偶阿贝尔概形的含义。所表示的函子
是 HomogeneousPicard 中构造的具体齐次 Picard 层。
这个定义不预设对偶概形或模概形存在。
我们用通常的泛性质刻画对偶概形，
并证明其底层表示概形的唯一性。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj

universe u

variable {g : ℕ} {S : Scheme.{u}}

/-- 对偶阿贝尔概形及其具体的规范化庞加莱线丛。 -/
structure DualAbelianData (A : Abelian.Schemes.AbelianScheme g S) where
  abelian : Abelian.Schemes.AbelianScheme g S
  representable : A.homogeneousPicardSheaf.obj.RepresentableBy abelian.scheme
  origin : ∀ T : Over S,
    representable.homEquiv (1 : T ⟶ abelian.scheme) =
      A.trivialHomogeneousPicardClass T
  poincare : Line.Bundles.LineBundle ((abelian.scheme ⊗ A.scheme).left)
  poincareHomogeneous : A.IsHomogeneousPicardClass abelian.scheme
    (Quotient.mk (Line.Bundles.LineBundle.isoSetoid _) poincare)
  universalClass : representable.homEquiv (𝟙 abelian.scheme) =
    (toSheafify (Scheme.fppfTopology.over S) A.homogeneousPicardPresheaf).app
      (.op abelian.scheme) ⟨Quotient.mk (Line.Bundles.LineBundle.isoSetoid _) poincare,
        poincareHomogeneous⟩
  normalizedAtAbelianZero : Nonempty
    ((Line.Bundles.LineBundle.pullback
        (lift (𝟙 abelian.scheme) (1 : abelian.scheme ⟶ A.scheme)).left poincare).sheaf ≅
      Line.Bundles.structureModule abelian.scheme.left)
  normalizedAtDualZero : Nonempty
    ((Line.Bundles.LineBundle.pullback
        (lift (1 : A.scheme ⟶ abelian.scheme) (𝟙 A.scheme)).left poincare).sheaf ≅
      Line.Bundles.structureModule A.scheme.left)

/-- 对偶概形的底层表示概形在同构意义下唯一。 -/
def DualAbelianData.uniqueUnderlyingIso {A : Abelian.Schemes.AbelianScheme g S}
    (D E : DualAbelianData A) : D.abelian.scheme ≅ E.abelian.scheme :=
  D.representable.uniqueUpToIso E.representable

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.Data
