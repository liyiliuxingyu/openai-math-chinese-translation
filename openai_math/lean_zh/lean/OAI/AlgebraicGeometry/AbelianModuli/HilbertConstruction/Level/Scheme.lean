import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Iff
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TorsionScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构所指定的几何同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g N : ℕ} {S : Scheme.{u}}

/-- 常值概形在其基底上平展。 -/
instance Level.Scheme.constantScheme_etale (S : Scheme.{u}) (I : Type u) :
    Etale (ConstantScheme.Iff.constantScheme S I).hom := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @Etale.{u}) (Q := @RingHom.Etale)
  change Etale (Sigma.desc (fun _ : I => 𝟙 S))
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u})
    (fun _ => inferInstanceAs (Etale (𝟙 S)))

/-- 常值概形在其基底上局部拟有限。 -/
instance Level.Scheme.constantScheme_locallyQuasiFinite (S : Scheme.{u}) (I : Type u) :
    LocallyQuasiFinite (ConstantScheme.Iff.constantScheme S I).hom := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @LocallyQuasiFinite.{u}) (Q := @RingHom.QuasiFinite)
  change LocallyQuasiFinite (Sigma.desc (fun _ : I => 𝟙 S))
  exact IsZariskiLocalAtSource.sigmaDesc (P := @LocallyQuasiFinite.{u})
    (fun _ => inferInstanceAs (LocallyQuasiFinite (𝟙 S)))

/-- 以有序标准水平模中的元素为标号的分裂概形。 -/
def Level.Scheme.constantFullLevelScheme (g N : ℕ) (S : Scheme.{u}) : Over S :=
  ConstantScheme.Iff.constantScheme S (ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)))

/-- 分裂概形表示常值有序水平函子。 -/
def Level.Scheme.constantFullLevelRepresentable (g N : ℕ) (S : Scheme.{u}) :
    (Abelian.Schemes.AbelianScheme.constantLevelFunctor g N S ⋙ forget GrpCat).RepresentableBy
      (Level.Scheme.constantFullLevelScheme g N S) where
  homEquiv {T} := (ConstantScheme.Iff.constantSchemePointsEquiv S _ T).trans (LocallyConstant.congrRight Equiv.ulift)
  homEquiv_comp h t := by
    apply LocallyConstant.ext
    intro x
    rfl

variable {A : Abelian.Schemes.AbelianScheme g S}

/-- 满水平结构将分裂概形与实际的挠子概形等同起来。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.schemeIso (level : A.FullLevel N) : Level.Scheme.constantFullLevelScheme g N S ≅ A.torsionScheme N :=
  ((Level.Scheme.constantFullLevelRepresentable g N S).ofIso
    (Functor.isoWhiskerRight level (forget GrpCat))).uniqueUpToIso (A.torsionRepresentable N)

/-- 几何平凡化将万有有序标号映到选定的基。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.schemeIso_hom_basis (level : A.FullLevel N) :
    level.schemeIso.hom ≫ A.torsionInclusion N =
      (level.hom.app (.op (Level.Scheme.constantFullLevelScheme g N S))
        ((Level.Scheme.constantFullLevelRepresentable g N S).homEquiv (𝟙 _))).val :=
  congrArg (fun x : A.torsionPoints N (Level.Scheme.constantFullLevelScheme g N S) => x.val)
    ((A.torsionSchemePointsEquiv N (Level.Scheme.constantFullLevelScheme g N S)).apply_symm_apply _)

/-- 由满水平结构可知挠子概形在基底上平展。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.torsion_etale (level : A.FullLevel N) : Etale (A.torsionScheme N).hom := by
  have : IsIso level.schemeIso.inv.left :=
    inferInstanceAs (IsIso (((Over.forget S).mapIso level.schemeIso).inv))
  have : Etale (Level.Scheme.constantFullLevelScheme g N S).hom :=
    Level.Scheme.constantScheme_etale S _
  rw [← level.schemeIso.inv.w]
  infer_instance

/-- 由满水平结构可知挠子概形局部拟有限。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.torsion_locallyQuasiFinite (level : A.FullLevel N) :
    LocallyQuasiFinite (A.torsionScheme N).hom := by
  have : IsIso level.schemeIso.inv.left :=
    inferInstanceAs (IsIso (((Over.forget S).mapIso level.schemeIso).inv))
  have : LocallyQuasiFinite (Level.Scheme.constantFullLevelScheme g N S).hom :=
    Level.Scheme.constantScheme_locallyQuasiFinite S _
  rw [← level.schemeIso.inv.w]
  infer_instance

/-- 带满水平结构的阿贝尔概形的挠子概形在基底上有限。 -/
theorem Abelian.Schemes.AbelianScheme.FullLevel.torsion_finite (level : A.FullLevel N) : IsFinite (A.torsionScheme N).hom := by
  have := level.torsion_locallyQuasiFinite
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
