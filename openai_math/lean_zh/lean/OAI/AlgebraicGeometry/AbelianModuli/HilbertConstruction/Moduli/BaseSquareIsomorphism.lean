import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Coherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基底方块给出的同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli

noncomputable section

/-! 基底映射的交换方块在两种逐次基变换之间给出实际的完整极化同构，其中包括阿贝尔概形及其对偶概形上的群结构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def Isomorphisms.LevelPreservingIso.ofEqualBaseMaps {S T : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (f h : T ⟶ S) (w : f = h) :
    Isomorphisms.LevelPreservingIso (A.pullback f) (A.pullback h) := by
  subst h
  exact Isomorphisms.LevelPreservingIso.refl (A.pullback f)

def Isomorphisms.LevelPreservingIso.baseSquare {S X Y Z : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (f : X ⟶ S) (h : Y ⟶ S) (p : Z ⟶ X) (q : Z ⟶ Y) (w : p ≫ f = q ≫ h) :
    Isomorphisms.LevelPreservingIso ((A.pullback f).pullback p) ((A.pullback h).pullback q) :=
  ((Isomorphisms.LevelPreservingIso.pullbackComp A f p).trans (Isomorphisms.LevelPreservingIso.ofEqualBaseMaps A (p ≫ f) (q ≫ h) w)).trans
    (Isomorphisms.LevelPreservingIso.pullbackComp A h q).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli
