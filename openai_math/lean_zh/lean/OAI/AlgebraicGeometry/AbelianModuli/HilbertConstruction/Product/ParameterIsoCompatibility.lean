import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Product.ParameterProjections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.OverIsoNaturality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.GraphParameterCompatibility
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数同构的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Product.ParameterIsoCompatibility

noncomputable section

/-! 沿参数映射作比较时，乘积比较同构保持源投影和固定的相对射影嵌入。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

universe u

theorem productParameterBaseChangeIso_fst {S : Scheme.{u}} {T M : Over S} (f : T ⟶ M) (A B : Over S) :
    (ParameterBaseChange.productParameterBaseChangeIso f A B).hom ≫
      (Over.pullback f.left).map (fst ((Over.pullback M.hom).obj A) ((Over.pullback M.hom).obj B)) =
        fst ((Over.pullback T.hom).obj A) ((Over.pullback T.hom).obj B) ≫ (Single.ParameterBaseChange.singleParameterBaseChangeIso f A).hom :=
  Cartesian.OverIsoNaturality.cartesianAmbientOverIso_natural f.left (ParameterBaseChange.productParameterBaseChangeMap f A B) (Single.ParameterBaseChange.singleParameterBaseChangeMap f A)
    (ParameterBaseChange.productParameterBaseChangeMap_isPullback f A B) (Single.ParameterBaseChange.singleParameterBaseChangeMap_isPullback f A)
    (fst _ _) (fst _ _) (ParameterProjections.productParameterBaseChangeMap_fst f A B)

theorem productParameterBaseChangeIso_embedding {S : Scheme.{u}} {T M : Over S} {A B : Over S} {n : ℕ}
    (f : T ⟶ M) (j : A ⊗ B ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) :
    (ParameterBaseChange.productParameterBaseChangeIso f A B).hom ≫ (Over.pullback f.left).map (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding M.hom j) =
      RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding T.hom j ≫
        (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso (RelativeProjective.BaseMaps.relativeProjectiveBaseMap f.left n) f.left
          (RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback f.left n)).hom :=
  Cartesian.OverIsoNaturality.cartesianAmbientOverIso_natural f.left (ParameterBaseChange.productParameterBaseChangeMap f A B) (RelativeProjective.BaseMaps.relativeProjectiveBaseMap f.left n)
    (ParameterBaseChange.productParameterBaseChangeMap_isPullback f A B) (RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback f.left n)
    (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding T.hom j) (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding M.hom j)
    (Relative.GraphParameterCompatibility.relativeProjectiveGraphEmbedding_parameter_natural f j).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Product.ParameterIsoCompatibility
