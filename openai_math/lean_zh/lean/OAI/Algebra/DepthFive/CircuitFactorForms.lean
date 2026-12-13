import OAI.Algebra.DepthFive.CircuitDegreeBounds
import OAI.Algebra.DepthFive.Homogeneity
import OAI.Algebra.DepthFive.ProductNormalization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335
universe u
variable {K : Type u} [CommSemiring K] {n : ℕ}

/-- 下层乘积所计算的值为标量乘以若干齐次线性形式之积，因子个数恰等于
其形式次数，重复输入仍保留为重复因子。 -/
theorem lowerValue_normal_form (c : Depth5Circuit K n) (i : Fin c.lowerCount) :
    ∃ a : K, ∃ factors : List (MvPolynomial (Fin n × Fin n × Fin n) K),
      factors.length = ((c.lowerInputs i).map c.bottomDegree).sum ∧
      (∀ p ∈ factors, p.IsHomogeneous 1) ∧
      lowerValue c i = MvPolynomial.C a * factors.prod := by
  let l := (c.lowerInputs i).map fun j => (bottomValue c j, c.bottomDegree j)
  have hl : ∀ q ∈ l, q.1.IsHomogeneous q.2 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact bottomValue_isHomogeneous c j
  have hle : ∀ q ∈ l, q.2 ≤ 1 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact bottomDegree_le_one c j
  obtain ⟨a, factors, hlen, hhom, hval⟩ := homogeneous_product_linear_factors l hl hle
  exact ⟨a, factors, by simpa [l, Function.comp_def] using hlen, hhom,
    by simpa [l, lowerValue, Function.comp_def] using hval⟩

/-- 中层和的每个加权项都可写成符合该中层和指定次数的线性因子乘积形式，
即使系数或乘积为零也成立。 -/
theorem middle_input_normal_form (c : Depth5Circuit K n) (i : Fin c.middleCount)
    (entry : K × Fin c.lowerCount) (hentry : entry ∈ c.middleInputs i) :
    ∃ a : K, ∃ factors : List (MvPolynomial (Fin n × Fin n × Fin n) K),
      factors.length = c.middleDegree i ∧
      (∀ p ∈ factors, p.IsHomogeneous 1) ∧
      MvPolynomial.C entry.1 * lowerValue c entry.2 =
        MvPolynomial.C a * factors.prod := by
  obtain ⟨a, factors, hlen, hhom, hval⟩ := lowerValue_normal_form c entry.2
  refine ⟨entry.1 * a, factors, hlen.trans (c.middleHomogeneous i entry hentry), hhom, ?_⟩
  simp [hval, mul_assoc]

end Problem335

end

end OAI
