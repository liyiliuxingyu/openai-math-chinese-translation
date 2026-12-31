import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Normalized.SmoothAffineDualProduct
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 乘积比较的代表元 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductComparisonRepresentative

noncomputable section

/-! 给出一个已证明等于典范纤维比较的代表元。
借助此等式可保留原来的比较，并避免在依赖证明类型中
反复展开伴随构造。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

private theorem exists_equal_comparison {A : Sort*} (a : A) : ∃ b : A, b = a := ⟨a, rfl⟩

def dualProductComparisonRepresentative (k : Type) [CommRing k] :=
  Classical.choose (exists_equal_comparison (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k))

theorem dualProductComparisonRepresentative_eq (k : Type) [CommRing k] :
    dualProductComparisonRepresentative k = Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k :=
  Classical.choose_spec (exists_equal_comparison (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k))

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductComparisonRepresentative
