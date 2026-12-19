import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarization.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 极化对象 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedObjects

noncomputable section

/-!
带极化和满水平结构的对象，配有到固定环境概形
经基变换到测试概形后所得概形的实际闭嵌入。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (P : Over S)

/-- 用积构造的测试环境概形就是较大测试环境概形的通常基变换。 -/
def embeddedFamilyAmbientBaseChangeIso {T U : Over S} (f : T ⟶ U) :
    (Over.pullback f.left).obj (FamilyFunctor.embeddedFamilyAmbient P U) ≅ FamilyFunctor.embeddedFamilyAmbient P T := by
  let h := FamilyFunctor.embeddedFamilyAmbient_isPullback P f
  exact Over.isoMk h.isoPullback.symm h.isoPullback_inv_snd

/-- 嵌入对象保留全部极化和有序满水平结构数据。 -/
structure EmbeddedPolarizedObject (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (T : Over S) where
  object : PolarizationData.PolarizedAbelianWithFullLevel g δ N T.left
  embedding : object.abelian.scheme ⟶ FamilyFunctor.embeddedFamilyAmbient P T
  closedImmersion : IsClosedImmersion embedding.left

attribute [instance] EmbeddedPolarizedObject.closedImmersion

namespace EmbeddedPolarizedObject

variable {P} {g N : ℕ} {δ : Fin g → ℕ} {T U : Over S}

/-- 忘掉附加结构就得到具体的理想层族。 -/
def closedFamily (A : EmbeddedPolarizedObject P g δ N T) :
    Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T) :=
  Closed.Families.FlatClosedFamily.ofEmbedding A.embedding

/-- 沿测试概形之间的映射同时拉回模数据和嵌入。 -/
def pullback (A : EmbeddedPolarizedObject P g δ N U) (f : T ⟶ U) :
    EmbeddedPolarizedObject P g δ N T where
  object := A.object.pullback f.left
  embedding := (Over.pullback f.left).map A.embedding ≫ (embeddedFamilyAmbientBaseChangeIso P f).hom
  closedImmersion := by
    have he : IsClosedImmersion ((Over.pullback f.left).map A.embedding).left :=
      MorphismProperty.overPullbackMap f.left A.embedding A.closedImmersion
    have hi : IsIso (embeddedFamilyAmbientBaseChangeIso P f).hom.left :=
      inferInstanceAs (IsIso ((Over.forget T.left).map (embeddedFamilyAmbientBaseChangeIso P f).hom))
    exact @IsClosedImmersion.comp _ _ _ ((Over.pullback f.left).map A.embedding).left
      (embeddedFamilyAmbientBaseChangeIso P f).hom.left he inferInstance

end EmbeddedPolarizedObject

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedObjects
