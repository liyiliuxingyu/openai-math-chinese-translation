import OAI.Geometry.Arnold.Degeneracy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators ContDiff
open scoped Topology NNReal
open Set Filter

namespace ArnoldCounterexample

/-- Hamilton 情形的反例，给出全部不动点、适用于所有光滑函数的下界，
以及一个在商切空间中确实非零的特征向量。 -/
theorem main :
    ∃ φ : Q3 ≃ Q3, IsHamiltonian φ ∧ (fixedSet φ).encard = 3 ∧
      (3 : ℕ∞) < 4 ∧ 4 ≤ criticalNumber ∧ HasDegenerateFixedPoint φ := by
  exact ⟨Construction.mainEquiv, Construction.main_isHamiltonian,
    Construction.main_fixed_encard, by norm_num, four_le_criticalNumber,
    Construction.main_degenerate⟩

end ArnoldCounterexample

end

end OAI
