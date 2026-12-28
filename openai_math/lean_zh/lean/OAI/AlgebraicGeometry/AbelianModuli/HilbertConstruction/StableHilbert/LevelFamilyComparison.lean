import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LevelPointFamilyIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 带级结构的族的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LevelFamilyComparison.StableHilbertLevel

noncomputable section

/-! 沿指定的遗忘映射，实际的标记坐标片族与原来的满级万有族一致，
其中包括群结构、有序级结构以及原来的
射影表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {n m : ℕ}
    (i : Fin m) (j : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m)
    (D : ℕ) (H : Polynomial ℚ)
    (hH : HilbertScheme.Presentations.BoundedHilbert.DegreeLocus.GradedHilbert.RankProfileRealizes.{u} n D (HilbertScheme.Presentations.Polynomial.DegreeRankProfile.GradedHilbert.polynomialDegreeRankProfile.{u} n D H) H)
    (g : ℕ) (Hm Hi : Polynomial ℚ) (N : ℕ) [NeZero N]
    (labels : Fin m ≃ Multiplicative (Fin (2 * g) → ZMod N))

variable {T : Over (Spec (CommRingCat.of R))} (u : T ⟶ LevelParameter.StableHilbertLevel.parameter R i j D H hH g Hm Hi N labels)

instance pointFamilyIso_isMonHom :
    (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).GroupCompatible :=
  (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).groupCompatible

theorem pointFamilyIso_level :
    (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).LevelCompatible :=
  (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).levelCompatible

theorem pointFamilyIso_embedding_left :
    (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).NativeEmbeddingCompatible :=
  (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).nativeEmbeddingCompatible

theorem pointFamilyIso_embedding :
    (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).EmbeddingCompatible :=
  (LevelPointFamilyIso.StableHilbertLevel.pointFamilyRecovery R i j D H hH g Hm Hi N labels u).embeddingCompatible

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LevelFamilyComparison.StableHilbertLevel
