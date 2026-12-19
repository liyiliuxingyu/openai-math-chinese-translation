import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PullbackComposition
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 遗忘映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded

noncomputable section

/-!
从嵌入极化对象的类到原模预层及到平坦闭族的
具体预层的自然遗忘映射。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {P : Over S} {g N : ℕ} {δ : Fin g → ℕ} {T U : Over S}

theorem PolarizedIsomorphisms.EmbeddedPolarizedClasses.closedFamily_pullback (f : T ⟶ U)
    (q : PolarizedIsomorphisms.EmbeddedPolarizedClasses P g δ N U) :
    (q.pullback f).closedFamily = (FamilyFunctor.embeddedFlatFamilyFunctor P).map f.op q.closedFamily := by
  induction q using Quotient.inductionOn with
  | h A => exact A.closedFamily_pullback f

theorem PolarizedIsomorphisms.EmbeddedPolarizedClasses.forget_pullback (f : T ⟶ U)
    (q : PolarizedIsomorphisms.EmbeddedPolarizedClasses P g δ N U) :
    (q.pullback f).forget = Moduli.Isomorphisms.PolarizedLevelClasses.pullback f.left q.forget := by
  induction q using Quotient.inductionOn with
  | h A => rfl

/-- 忘掉射影嵌入，保留完整的带极化和满水平结构的类。 -/
def ForgetfulMaps.embeddedForgetModuli (P : Over S) (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) :
    PullbackComposition.embeddedPolarizedFunctor P g δ N ⟶ Moduli.Functor.polarizedLevelModuliOver g δ N S where
  app T := TypeCat.ofHom PolarizedIsomorphisms.EmbeddedPolarizedClasses.forget
  naturality _ _ f := by
    ext q
    exact PolarizedIsomorphisms.EmbeddedPolarizedClasses.forget_pullback f.unop q

/-- 忘掉代数群、极化和水平结构，保留定义理想所给出的族。 -/
def ForgetfulMaps.embeddedForgetClosedFamily (P : Over S) (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) :
    PullbackComposition.embeddedPolarizedFunctor P g δ N ⟶ FamilyFunctor.embeddedFlatFamilyFunctor P ⋙ uliftFunctor.{u + 1, u} where
  app T := TypeCat.ofHom (fun q => ULift.up (PolarizedIsomorphisms.EmbeddedPolarizedClasses.closedFamily q))
  naturality _ _ f := by
    ext q
    exact congrArg ULift.up (PolarizedIsomorphisms.EmbeddedPolarizedClasses.closedFamily_pullback f.unop q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded
