import OAI.Combinatorics.EuclideanRamsey.Nine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 圆上九点构型的具体有理参数化。 -/

noncomputable section
namespace EuclideanRamsey.NineStatement

/-- 欧氏平面中九个点的有理参数化。 -/
def literalCircleConfig (t : Fin 9 → ℝ) (i : Fin 9) : Space 2 :=
  WithLp.toLp 2 ![(1 - (t i)^2) / (1 + (t i)^2),
    (2 * t i) / (1 + (t i)^2)]

theorem literalCircleConfig_eq (t : Fin 9 → ℝ) :
    literalCircleConfig t = NineGeometry.circleConfig t := by
  funext i
  ext j
  fin_cases j <;>
    simp [literalCircleConfig, NineGeometry.circleConfig]

/-- 若单位圆上九个点的参数在有理数域上代数无关，
则这九个点构成一个不具有拉姆齐性质的构型。 -/
theorem nine_circle_configuration (t : Fin 9 → ℝ)
    (ht : AlgebraicIndependent ℚ t) :
    Function.Injective (literalCircleConfig t) ∧
      (∀ i, dist (literalCircleConfig t i) 0 = 1) ∧
      ¬ Ramsey (literalCircleConfig t) := by
  rw [literalCircleConfig_eq]
  exact NineMain.nine_circle_configuration t ht

end EuclideanRamsey.NineStatement

end

end OAI
