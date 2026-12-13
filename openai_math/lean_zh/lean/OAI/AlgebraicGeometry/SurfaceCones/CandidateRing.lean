import OAI.AlgebraicGeometry.SurfaceCones.RingProperties
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 完备化的曲面锥

OpenAI 的论文
*《不存在小 Cohen–Macaulay 模的完备局部整环》*（2026）中显式构造的 Kummer 曲面
给出了 ℂ 上一个三维完备正规诺特局部整环。
-/

namespace SmallCM

/-- 曲面锥完备化后的环论性质。 -/
theorem candidate_ring_properties :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsIntegrallyClosed R) (_ : IsLocalRing R) (_ : Algebra ℂ R),
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
      ringKrullDim R = 3 ∧
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R)) := by
  let := ExplicitCone.actualCompletion_noetherian
  exact ⟨ExplicitCone.completedRing, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ExplicitCone.completedRing_dimension, ExplicitCone.completedRing_residue_bijective⟩

end SmallCM

end OAI
