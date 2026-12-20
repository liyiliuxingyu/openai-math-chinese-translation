import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsLocalRigidity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.FiberEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 函数的刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsRigidity

noncomputable section

/-! 整体函数的刚性可以在连通的参数概形上传播，即使存在幂零元也如此。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X T Y : Scheme.{u}}

theorem globalFunctions_globalRigidity (p : X ⟶ T) [UniversallyClosed p]
    (hp : ∀ V : T.Opens, IsIso (p ∣_ V).appTop) (hopen : IsOpenMap p)
    [PreconnectedSpace T] (σ : T ⟶ X) (hσ : σ ≫ p = 𝟙 _) (f : X ⟶ Y) [Y.IsSeparated]
    (s : T) (y : Y) (hy : ∀ x : X, p x = s → f x = y) : f = p ≫ σ ≫ f := by
  apply Connected.FiberEquality.connectedFamily_eq_of_localEquality p hopen f (p ≫ σ ≫ f)
  · intro t ht
    apply FunctionsLocalRigidity.globalFunctions_localRigidity p hp σ hσ f t (f (σ t))
    intro x hx
    have he := EqualizerFiberLocus.equalizerFiberLocus_map_eq p f (p ≫ σ ≫ f) t ht x hx
    change f x = f (σ (p x)) at he
    exact he.trans (congrArg (fun a => f (σ a)) hx)
  · obtain ⟨V, hs, hV⟩ := FunctionsLocalRigidity.globalFunctions_localRigidity p hp σ hσ f s y hy
    exact ⟨s, EqualizerFiberLocus.restrictionEq_le_equalizerFiberLocus p f (p ≫ σ ≫ f) V hV hs⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsRigidity
