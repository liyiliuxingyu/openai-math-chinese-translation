import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceReindex
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ParameterScheme
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ParameterLoci
import Mathlib.Data.Fintype.EquivFin
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 射影表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ProjectivePresentation

noncomputable section

/-!
构造出的 Grassmann 概形具有具体的 HilbertConstruction 射影表示。
坐标维数由有限的 Plücker 指标集给出。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem overIso_closedImmersion {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) :
    IsClosedImmersion e.hom.left := by
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  infer_instance

def finiteProjectiveCoordinateEquiv (σ : Type u) [Fintype σ] [Nonempty σ] :
    σ ≃ Fin ((Fintype.card σ - 1) + 1) :=
  Fintype.equivFinOfCardEq (by
    have h := Fintype.card_pos (α := σ)
    omega)

variable {ι ν : Type u} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable [Nonempty (ι → ν)]

/-- 有限 Plücker 嵌入在任意基底上给出标准射影表示。 -/
def grassmannProjectivePresentation (S : Scheme.{u}) :
    Projective.ProjectivePresentations.ProjectivePresentation (ParameterScheme.grassmannParameterScheme (ι := ι) (ν := ν) S) where
  dimension := Fintype.card (ι → ν) - 1
  embedding := ParameterScheme.grassmannParameterEmbedding S ≫
    (Projective.SpaceReindex.relativeProjectiveSpaceReindexIso S (finiteProjectiveCoordinateEquiv (ι → ν))).hom
  closedImmersion := by
    change IsClosedImmersion ((ParameterScheme.grassmannParameterEmbedding (ι := ι) (ν := ν) S).left ≫
      (Projective.SpaceReindex.relativeProjectiveSpaceReindexIso S (finiteProjectiveCoordinateEquiv (ι → ν))).hom.left)
    exact @IsClosedImmersion.comp _ _ _ _ _
      (ParameterScheme.grassmannParameterEmbedding_isClosedImmersion S)
      (overIso_closedImmersion _)

def grassmannQuasiProjectivePresentation (S : Scheme.{u}) :
    Projective.ProjectivePresentations.QuasiProjectivePresentation (ParameterScheme.grassmannParameterScheme (ι := ι) (ν := ν) S) :=
  (grassmannProjectivePresentation S).quasiProjective

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ProjectivePresentation
