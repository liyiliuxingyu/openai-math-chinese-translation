import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.HomFieldDetection
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.IsomorphismUniquenessOverField
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.Products
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 有射影表示时的刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityProjectiveBase

noncomputable section

/-! 若阿贝尔概形有射影表示，则在局部诺特基底上，保持水平数至少为三的满水平结构的实际极化同构具有唯一性。这也包括非既约基底。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
variable (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

theorem polarizedIsomorphisms_subsingleton_of_productEmbedding {n : ℕ}
    (j : A.abelian.scheme ⊗ B.abelian.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n)
    [IsClosedImmersion j.left] (hN : 3 ≤ N) : Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A B) := by
  refine ⟨fun e d => ?_⟩
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e d
  apply Embedded.HomFieldDetection.embeddedAbelianHom_eq_of_fieldPullbacks A.abelian B.abelian j
  intro K _ b
  have := IsomorphismUniquenessOverField.polarizedIsomorphisms_subsingleton_overField (A.pullback b) (B.pullback b) hN
  exact congrArg (fun f : Moduli.Isomorphisms.LevelPreservingIso (A.pullback b) (B.pullback b) => f.abelian.hom)
    (Subsingleton.elim (e.pullback b) (d.pullback b))

theorem polarizedIsomorphisms_subsingleton_of_projectivePresentations
    (PA : Projective.ProjectivePresentations.ProjectivePresentation A.abelian.scheme) (PB : Projective.ProjectivePresentations.ProjectivePresentation B.abelian.scheme)
    (hN : 3 ≤ N) : Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A B) :=
  polarizedIsomorphisms_subsingleton_of_productEmbedding A B (PA.product PB).embedding hN

theorem polarizedIsomorphisms_subsingleton_of_sourceProjective
    (PA : Projective.ProjectivePresentations.ProjectivePresentation A.abelian.scheme) (hN : 3 ≤ N) :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A B) := by
  refine ⟨fun e d => ?_⟩
  let PB := PA.ofSourceIso e.abelian.symm
  have := polarizedIsomorphisms_subsingleton_of_projectivePresentations A B PA PB hN
  exact Subsingleton.elim e d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityProjectiveBase
