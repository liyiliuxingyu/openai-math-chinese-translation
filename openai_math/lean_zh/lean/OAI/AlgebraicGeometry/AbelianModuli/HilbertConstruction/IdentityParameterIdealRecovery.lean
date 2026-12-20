import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Functor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 恒等参数下理想的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdentityParameterIdealRecovery

noncomputable section

/-! 在基概形上的每个检验概形上，恒等参数所对应的理想拉回就是沿源投影的拉回。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

def overProductSourceMap {S : Scheme.{u}} (X T : Over S) : (T ⨯ X).left ⟶ X.left :=
  (prod.snd : T ⨯ X ⟶ X).left

theorem overProductSourceMap_natural {S : Scheme.{u}} (X : Over S) {T U : Over S} (a : T ⟶ U) :
    HilbertScheme.Presentations.Hilbert.Functor.ambientMap X a ≫ overProductSourceMap X U = overProductSourceMap X T := by
  change ((prod.map a (𝟙 X)) ≫ (prod.snd : U ⨯ X ⟶ X)).left = (prod.snd : T ⨯ X ⟶ X).left
  rw [prod.map_snd, Category.comp_id]

theorem identityParameter_ideal_recovery {S : Scheme.{u}} (X : Over S)
    (I : X.left.IdealSheafData) (T : Over S) :
    (I.comap (overProductSourceMap X (Over.mk (𝟙 S)))).comap
      (HilbertScheme.Presentations.Hilbert.Functor.ambientMap X (Over.mkIdTerminal.from T)) =
        I.comap (overProductSourceMap X T) :=
  (I.comap_comp _ _).symm.trans (congrArg (fun a => I.comap a) (overProductSourceMap_natural X _))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdentityParameterIdealRecovery
