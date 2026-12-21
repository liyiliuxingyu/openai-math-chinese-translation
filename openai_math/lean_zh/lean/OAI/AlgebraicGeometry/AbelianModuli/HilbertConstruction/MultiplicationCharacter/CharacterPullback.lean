import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultiplicationCharacter.Sheaves
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.SummandFunctoriality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 特征标的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的倍乘特征标直和项是相应投影算子拉回后的分裂像，因而与任意概形拉回可交换。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) (level : A.FullLevel N)

def Abelian.Schemes.AbelianScheme.multiplicationCharacterPullbackIso {Y : Scheme.{u}} (f : Y ⟶ A.scheme.left)
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) (hN : (N : K) ≠ 0) :
    (Scheme.Modules.pullback f).obj (A.multiplicationCharacterSheaf level χ) ≅
      IdempotentSheafSummands.idempotentSheafSummand ((Scheme.Modules.pullback f).map
        (A.fullLevelMultiplicationProjector (Coefficient.ModulePresheaf.schemeCoefficientMap A.scheme.hom) level χ)) :=
  Sheaf.SummandFunctoriality.sheafSummandPullbackIso f _
    (A.fullLevelMultiplicationProjector_idempotent (Coefficient.ModulePresheaf.schemeCoefficientMap A.scheme.hom) level χ hN)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
