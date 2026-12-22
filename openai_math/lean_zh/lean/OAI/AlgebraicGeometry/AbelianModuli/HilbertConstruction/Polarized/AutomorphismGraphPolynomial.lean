import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.ExternalSquareEmbedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Ampleness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.MorphismGraphSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 自同构的图像多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 利用所构造的典范极化丛外张量平方的射影嵌入，可为所有带满水平结构的极化自同构的图像给出同一个实际的希尔伯特多项式。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

def PolarizationData.PolarizedAbelianWithFullLevel.automorphismGraphPowerEmbedding :
    Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (Graph.ExternalTensorBundle.externalTensorBundle A.graphBundle A.graphBundle)
      (A.abelian.scheme ⊗ A.abelian.scheme).hom :=
  Ample.ExternalSquareEmbedding.ampleExternalSquarePowerEmbedding (A := A.abelian.scheme) A.graphBundle A.graphBundle_isAmple_overAlgClosed

def PolarizationData.PolarizedAbelianWithFullLevel.automorphismGraphPolynomial : Polynomial ℚ :=
  Classical.choose (A.automorphismGraphPowerEmbedding.exists_common_graphHilbertPolynomial A.graphBundle)

theorem PolarizationData.PolarizedAbelianWithFullLevel.automorphismGraphPolynomial_spec (e : Moduli.Isomorphisms.LevelPreservingIso A A) :
    Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial
      (A.automorphismGraphPowerEmbedding.relativeMorphism A.graphBundle A.graphBundle)
      A.automorphismGraphPolynomial e.abelian.hom :=
  Classical.choose_spec (A.automorphismGraphPowerEmbedding.exists_common_graphHilbertPolynomial A.graphBundle)
    e.abelian.hom ⟨e.graphBundleIso⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
