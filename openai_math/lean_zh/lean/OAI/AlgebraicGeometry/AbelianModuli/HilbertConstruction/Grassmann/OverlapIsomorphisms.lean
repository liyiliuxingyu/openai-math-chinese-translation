import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapEquivalence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 交叠概形的同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapIsomorphisms

noncomputable section

/-! Grassmann 概形各坐标图的主开交叠概形之间的具体同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))

/-- 自然标架变换将两个局部化的坐标代数等同起来。 -/
def grassmannOverlapAlgebraIso :
    OverlapSchemes.grassmannOverlapCoordinateAlgebra R τ ≅ OverlapSchemes.grassmannOverlapCoordinateAlgebra R τ.symm :=
  (OverlapFunctor.grassmannOverlapCorepresentable R τ).uniqueUpToIso
    ((OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).ofIso (OverlapEquivalence.grassmannOverlapFunctorIso R τ).symm)

/-- 所诱导的代数映射按指定的标架变换作用于万有点。 -/
theorem grassmannOverlapAlgebraIso_universal :
    (OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).homEquiv (grassmannOverlapAlgebraIso R τ).inv =
      OverlapEquivalence.grassmannOverlapPointEquiv τ ((OverlapFunctor.grassmannOverlapCorepresentable R τ).homEquiv (𝟙 _)) := by
  change (OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).homEquiv
    ((OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).homEquiv.symm _) = _
  exact (OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).homEquiv.apply_symm_apply _

/-- 在每个系数代数上，所诱导的映射恰为标架变换。 -/
theorem grassmannOverlapAlgebraIso_comp {A : CommAlgCat.{u} R}
    (f : OverlapSchemes.grassmannOverlapCoordinateAlgebra R τ ⟶ A) :
    (OverlapFunctor.grassmannOverlapCorepresentable R τ.symm).homEquiv ((grassmannOverlapAlgebraIso R τ).inv ≫ f) =
      OverlapEquivalence.grassmannOverlapPointEquiv τ ((OverlapFunctor.grassmannOverlapCorepresentable R τ).homEquiv f) := by
  rw [Functor.CorepresentableBy.homEquiv_comp, grassmannOverlapAlgebraIso_universal]
  rw [(OverlapFunctor.grassmannOverlapCorepresentable R τ).homEquiv_eq f]
  exact ((OverlapEquivalence.grassmannOverlapFunctorIso R τ).hom.naturality_apply f _).symm

/-- 两个主开子概形在基环上同构。 -/
def grassmannOverlapSchemeIso : OverlapSchemes.grassmannOverlapScheme R τ ≅ OverlapSchemes.grassmannOverlapScheme R τ.symm :=
  (algSpec (CommRingCat.of R)).mapIso (grassmannOverlapAlgebraIso R τ).symm.op

/-- 到另一张仿射坐标图中的包含确为开浸入。 -/
def grassmannOverlapAlternateι : OverlapSchemes.grassmannOverlapScheme R τ ⟶ AffineCharts.grassmannAffineChart R k l :=
  (grassmannOverlapSchemeIso R τ).hom ≫ OverlapSchemes.grassmannOverlapι R τ.symm

instance grassmannOverlapAlternateι_isOpenImmersion :
    IsOpenImmersion (grassmannOverlapAlternateι R τ).left := by
  have : IsIso (grassmannOverlapSchemeIso R τ).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (grassmannOverlapSchemeIso R τ).hom))
  exact IsOpenImmersion.comp _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapIsomorphisms
