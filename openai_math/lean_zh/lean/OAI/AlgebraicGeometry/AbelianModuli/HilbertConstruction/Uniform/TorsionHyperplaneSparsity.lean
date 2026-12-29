import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Uniform.TorsionHyperplaneBound
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AuxiliaryLevelFrameBounds
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 超平面上挠点的稀疏性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 只要 n² 超过固定截面秩与 D 之积，每个非零
超平面所含的 n 挠点数就严格小于全体 n 挠点数
除以截面秩。这是选取射影标架时所用的数值条件，
其中 D 由实际的交数界给出。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj Classical
universe u v

theorem PolarizationData.PolarizedAbelianWithFullLevel.uniformGraphPower_torsion_hyperplanes_sparse
    {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))
    (hg : 0 < g) (hδ : ∀ i, 0 < δ i) (hN : 3 ≤ N) (hNk : (N : K) ≠ 0)
    (n : ℕ) (hn : 0 < n) (level : A.abelian.FullLevel n)
    (hlarge : Graph.EmbeddingNumerics.graphUniformEmbeddingSectionRank g δ * Uniform.GraphIntersectionData.graphTorsionHyperplaneDegree g δ < n ^ 2)
    {κ : Type v} [Fintype κ] (x : κ → A.abelian.scheme.left) (hx : Function.Injective x)
    (hcard : Fintype.card κ = n ^ (2 * g))
    (hxn : ∀ i, (A.abelian.multiplication n).left (x i) =
      η[A.abelian.scheme].left (IsLocalRing.closedPoint K))
    (a : Line.Bundles.structureModule A.abelian.scheme.left ⟶
      (A.graphBundle.tensorPower (Graph.EmbeddingNumerics.graphUniformEmbeddingDegree g δ)).sheaf) (ha : a ≠ 0) :
    Graph.EmbeddingNumerics.graphUniformEmbeddingSectionRank g δ *
      (Finset.univ.filter (fun i => x i ∉ Ample.LineBundles.sectionNonvanishing a)).card < Fintype.card κ := by
  let J := Finset.univ.filter (fun i => x i ∉ Ample.LineBundles.sectionNonvanishing a)
  have hcount := A.uniformGraphPower_torsion_hyperplane_card_le hg hδ hN hNk n hn level a ha
    (fun i : J => x i.val)
    (fun i j h => Subtype.ext (hx h))
    (fun i => (Finset.mem_filter.mp i.property).2) (fun i => hxn i.val)
  have hcount' : J.card ≤ Uniform.GraphIntersectionData.graphTorsionHyperplaneDegree g δ * n ^ (2 * g - 2) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcount
  rw [hcard]
  exact AuxiliaryLevelFrameBounds.torsionCount_sparse_of_degree_bound g (Graph.EmbeddingNumerics.graphUniformEmbeddingSectionRank g δ)
    (Uniform.GraphIntersectionData.graphTorsionHyperplaneDegree g δ) n J.card hg hn hlarge hcount'

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
