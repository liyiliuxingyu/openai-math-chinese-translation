import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.QuasiProjectiveCompositeImmersion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.QuasiProjectiveParameterCuts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拟射影表示的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 诺特基底上的拟射影表示可以通过到射影乘积紧化的实际浸入来复合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

def Projective.ProjectivePresentations.QuasiProjectivePresentation.composition {S : Scheme.{u}} [IsNoetherian S] {M : Over S} {X : Over M.left}
    (P : Projective.ProjectivePresentations.QuasiProjectivePresentation M) (Q : Projective.ProjectivePresentations.QuasiProjectivePresentation X) :
    Projective.ProjectivePresentations.QuasiProjectivePresentation ((Over.map M.hom).obj X) := by
  have : IsNoetherian M.left := P.noetherian
  have : IsNoetherian X.left := Q.noetherian
  have : TopologicalSpace.NoetherianSpace ((Over.map M.hom).obj X).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace X.left)
  have : IsImmersion (QuasiProjectiveCompositeImmersion.quasiProjectiveCompositeEmbedding P Q).left :=
    QuasiProjectiveCompositeImmersion.quasiProjectiveCompositeEmbedding_immersion P Q
  have : QuasiCompact (QuasiProjectiveCompositeImmersion.quasiProjectiveCompositeEmbedding P Q).left := inferInstance
  exact (QuasiProjectiveCompositeImmersion.quasiProjectiveCompositeProjectivePresentation P Q).quasiProjectiveImmersion
    (QuasiProjectiveCompositeImmersion.quasiProjectiveCompositeEmbedding P Q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
