import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.ReducedFibers
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 支撑 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 域上阿贝尔概形的连通约化全空间及约化的自身纤维积。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {K : Type u} [Field K] {g : ℕ}

theorem Abelian.Schemes.AbelianScheme.geometricallyReduced (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) :
    GeometricallyReduced A.scheme.hom := Smooth.ReducedFibers.smooth_geometricallyReduced A.scheme.hom

theorem Abelian.Schemes.AbelianScheme.reduced_overField (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) : IsReduced A.scheme.left :=
  Smooth.ReducedFibers.smoothOverField_isReduced A.scheme.hom

theorem Abelian.Schemes.AbelianScheme.connected_overField (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) : ConnectedSpace A.scheme.left :=
  GeometricallyConnected.connectedSpace_of_subsingleton A.scheme.hom

theorem Abelian.Schemes.AbelianScheme.selfProduct_reduced_overField (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) :
    IsReduced (A.scheme ⊗ A.scheme).left := by
  change IsReduced (Limits.pullback A.scheme.hom A.scheme.hom)
  exact Smooth.ReducedFibers.smoothOverField_isReduced (Limits.pullback.snd A.scheme.hom A.scheme.hom ≫ A.scheme.hom)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
