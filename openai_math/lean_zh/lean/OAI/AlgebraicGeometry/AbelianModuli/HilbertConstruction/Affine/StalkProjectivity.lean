import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.ModuleFreenessReflection
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.AlgebraicGeometry.AffineScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 茎与投射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.StalkProjectivity

noncomputable section

/-! 仿射概形的函数环上的有限表示模，若向每个局部环作标量扩张后均为自由模，则它是投射模。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct
universe u

theorem affineModule_projective_of_stalkTensor_free (S : Scheme.{u}) [IsAffine S]
    (M : Type u) [AddCommGroup M] [Module Γ(S, ⊤) M] [Module.FinitePresentation Γ(S, ⊤) M]
    (hM : ∀ x : S, letI : Algebra Γ(S, ⊤) (S.presheaf.stalk x) :=
      (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
      Module.Free (S.presheaf.stalk x) ((S.presheaf.stalk x) ⊗[Γ(S, ⊤)] M)) :
    Module.Projective Γ(S, ⊤) M := by
  apply Module.projective_of_localization_maximal
  intro I hI
  have : I.IsMaximal := hI
  let p : PrimeSpectrum Γ(S, ⊤) := ⟨I, inferInstance⟩
  let x : S := (isAffineOpen_top S).fromSpec p
  let A := S.presheaf.stalk x
  let : Algebra Γ(S, ⊤) A := (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : IsLocalization I.primeCompl A :=
    (isAffineOpen_top S).isLocalization_stalk' p trivial
  have : Module.Free A (A ⊗[Γ(S, ⊤)] M) := hM x
  have : IsLocalizedModule I.primeCompl (TensorProduct.mk Γ(S, ⊤) A M 1) :=
    (isLocalizedModule_iff_isBaseChange I.primeCompl A _).mpr (TensorProduct.isBaseChange Γ(S, ⊤) M A)
  have : Module.Free (Localization I.primeCompl) (LocalizedModule I.primeCompl M) :=
    Localized.ModuleFreenessReflection.free_canonical_of_isLocalizedModule_of_free I.primeCompl A (TensorProduct.mk Γ(S, ⊤) A M 1)
  exact Module.Projective.of_free

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.StalkProjectivity
