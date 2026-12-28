import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.NormalizedEmbeddingCoverage
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Coherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 基态射与覆盖性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert

noncomputable section

/-! 归一化图像嵌入在利用基态射等式以及两个拉回的
典范复合时保持原来的族。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable (R : Type u) [CommRing R]

def NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding.baseCongr
    {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ} [NeZero N]
    {A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S} {i : Fin (N ^ (2 * g))}
    {f f' : S ⟶ Spec (.of R)}
    (D : NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding R (Over.mk f) A i) (h : f = f') :
    NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding R (Over.mk f') A i := by
  subst f'
  exact D

def NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding.ofPullbackComp
    {S T U : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ} [NeZero N]
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (p : T ⟶ S) (q : U ⟶ T)
    (b : S ⟶ Spec (.of R)) {i : Fin (N ^ (2 * g))}
    (D : NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding R (Over.mk (q ≫ (p ≫ b))) ((A.pullback p).pullback q) i) :
    NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding R (Over.mk ((q ≫ p) ≫ b)) (A.pullback (q ≫ p)) i :=
  NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding.ofLevelIso R _
    (NormalizedEmbeddingCoverage.StableHilbertCoverage.NormalizedGraphEmbedding.baseCongr R D (Category.assoc q p b).symm)
    (Moduli.Isomorphisms.LevelPreservingIso.pullbackComp A p q).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert
