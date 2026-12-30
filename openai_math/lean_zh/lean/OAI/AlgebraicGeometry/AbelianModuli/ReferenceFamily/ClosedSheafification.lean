import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFppfCovers
import Mathlib.CategoryTheory.Sites.LocallyBijective
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 代数闭域上的层化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ClosedSheafification

noncomputable section

/-! 在代数闭域值点处，fppf 层化不改变任何截面。两个方向
都由实际的局部比较以及下述事实推出，即该点处的每个
覆盖筛都包含恒等态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

theorem fppf_toSheafify_bijective_at_algClosed {S : Scheme} {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) (F : (Over S)ᵒᵖ ⥤ Type 1) :
    Function.Bijective ((toSheafify (Scheme.fppfTopology.over S) F).app (.op (Over.mk s))) := by
  let J := Scheme.fppfTopology.over S
  let φ := toSheafify J F
  constructor
  · intro a b h
    apply (Presheaf.equalizerSieve_eq_top_iff (F := F) (X := .op (Over.mk s)) a b).mp
    exact HilbertConstruction.ClosedFppfCovers.algClosed_over_fppf_cover_eq_top s _ (Presheaf.equalizerSieve_mem J φ a b h)
  · intro b
    have he := HilbertConstruction.ClosedFppfCovers.algClosed_over_fppf_cover_eq_top s _ (Presheaf.imageSieve_mem J φ b)
    have hi : Presheaf.imageSieve φ b (𝟙 (Over.mk s)) := by
      rw [he]
      trivial
    obtain ⟨a, ha⟩ := hi
    refine ⟨a, ?_⟩
    change φ.app (.op (Over.mk s)) a = (sheafify J F).map (𝟙 (.op (Over.mk s))) b at ha
    rw [Functor.map_id_apply] at ha
    exact ha

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ClosedSheafification
