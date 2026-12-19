import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.EmbeddingCartesianKernels
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 笛卡儿条件下的相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 以笛卡儿方式恢复指定的嵌入，意味着由理想定义的实际平坦族相等。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Closed.Families.FlatClosedFamily.eq_pullbackAlong_of_isPullback
    {S T : Scheme.{u}} {P : Over S} {Q : Over T}
    (F : Closed.Families.FlatClosedFamily Q) (G : Closed.Families.FlatClosedFamily P)
    (p : Q.left ⟶ P.left) (f : T ⟶ S) (hp : IsPullback p Q.hom P.hom f)
    (q : F.scheme.left ⟶ G.scheme.left) (hq : IsPullback q F.inclusion.left G.inclusion.left p) :
    F = G.pullbackAlong p f hp := by
  have hF : F.inclusion.left.ker = F.ideal := F.ideal.ker_subschemeι
  have hG : G.inclusion.left.ker = G.ideal := G.ideal.ker_subschemeι
  have h := Closed.EmbeddingCartesianKernels.closedEmbedding_ker_of_isPullback F.inclusion.left G.inclusion.left q p hq.flip
  apply Closed.Families.FlatClosedFamily.ext
  exact hF.symm.trans (h.trans (congrArg (fun I => I.comap p) hG))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
