import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultiplicationCharacter.PullbackIdentification
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterLineBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拉回后得到的线丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的倍乘特征标层沿倍乘映射拉回后成为线丛，其标架由已证得的常值挠子特征标丛的标架转移而来。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) (level : A.FullLevel N)

def Abelian.Schemes.AbelianScheme.multiplicationCharacterPullbackLineBundle
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) (hN : (N : K) ≠ 0) :
    Line.Bundles.LineBundle A.scheme.left := by
  let G := ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N))
  let c := Coefficient.ModulePresheaf.schemeCoefficientMap A.scheme.hom
  have hG := TameCharacters.fullLevelCharacter_order_nonzero K g N hN
  have := TameCharacters.tameFiniteAbelian_hasEnoughRoots K G hG
  let L := Constant.CharacterLineBundles.constantCharacterLineBundle c G χ hG
  let e : (Scheme.Modules.pullback (A.multiplication N).left).obj
      (A.multiplicationCharacterSheaf level χ) ≅ L.sheaf :=
    A.multiplicationCharacterComparisonIso level χ hN ≪≫
      eqToIso (Constant.CharacterLineBundles.constantCharacterLineBundle_sheaf c G χ hG).symm
  refine ⟨(Scheme.Modules.pullback (A.multiplication N).left).obj
    (A.multiplicationCharacterSheaf level χ), ?_⟩
  intro x
  obtain ⟨U, hx, ⟨frame⟩⟩ := L.locallyTrivial x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ frame⟩⟩

theorem Abelian.Schemes.AbelianScheme.multiplicationCharacterPullbackLineBundle_sheaf
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) (hN : (N : K) ≠ 0) :
    (A.multiplicationCharacterPullbackLineBundle level χ hN).sheaf =
      (Scheme.Modules.pullback (A.multiplication N).left).obj
        (A.multiplicationCharacterSheaf level χ) := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
