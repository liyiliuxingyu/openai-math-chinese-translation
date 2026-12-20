import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EulerPullbackIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 以恒等映射为基时的 Euler 特征 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdentityBaseEuler

noncomputable section

/-! 沿与恒等检验概形作积所得的投影拉回线丛，保持它在基域上的 Euler 特征不变。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem coefficientEulerCharacteristic_identityBase {K : Type u} [Field K]
    {X : Scheme.{u}} [X.IsSeparated] (p : X ⟶ Spec (.of K)) (L : Line.Bundles.LineBundle X) :
    CohomologyEulerCharacteristic.coefficientEulerCharacteristic (pullback.fst (𝟙 (Spec (.of K))) p)
      (L.pullback (pullback.snd (𝟙 (Spec (.of K))) p)).sheaf =
        CohomologyEulerCharacteristic.coefficientEulerCharacteristic p L.sheaf := by
  let j := pullback.snd (𝟙 (Spec (.of K))) p
  have : IsIso j := inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (.of K))) p))
  have h : pullback.fst (𝟙 (Spec (.of K))) p = j ≫ p :=
    (Category.comp_id _).symm.trans pullback.condition
  exact (congrArg (fun q => CohomologyEulerCharacteristic.coefficientEulerCharacteristic q (L.pullback j).sheaf) h).trans
    (EulerPullbackIso.coefficientEulerCharacteristic_pullback_iso j p L)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdentityBaseEuler
