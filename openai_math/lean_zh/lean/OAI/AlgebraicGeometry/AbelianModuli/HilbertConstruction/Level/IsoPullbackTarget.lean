import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Coherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构拉回的目标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在与原来的极化拉回复合同构作复合之前，
先将目标的基底映射规范化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def Moduli.Isomorphisms.LevelPreservingIso.transPullbackCompOfEq
    {S U V : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    (F : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (a : U ⟶ S) (q : V ⟶ U) (b : V ⟶ S) (hb : b = q ≫ a)
    {A : PolarizationData.PolarizedAbelianWithFullLevel g δ N V}
    (e : Moduli.Isomorphisms.LevelPreservingIso A (F.pullback b)) :
    Moduli.Isomorphisms.LevelPreservingIso A ((F.pullback a).pullback q) := by
  subst b
  exact e.trans (Moduli.Isomorphisms.LevelPreservingIso.pullbackComp F a q).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
