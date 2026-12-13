import OAI.Analysis.KadisonSimilarity.UnconditionalMain
import OAI.Analysis.KadisonSimilarity.Similarity.KirchbergEndgame
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 由普适交换子估计和有限循环归约可推出
每个有界保幺表示的相似性。 -/

noncomputable section
namespace KadisonSimilarity

universe u v

/-- 定理 `thm:similarity` 断言，含幺 C*-代数的每个有界保幺复代数
表示都与某个 *-表示相似。 -/
theorem similarityTheorem : SimilarityTheorem.{u,v} := by
  intro A _ H _ _ _ π
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact similarity_of_uniformCommutator (le_of_lt universalConstant_pos)
    uniformCommutatorEstimate π

/-- 普适估计蕴含任意代数的导子判据。 -/
theorem kirchbergDerivationCriterion_proved (A : Type u) [CStarAlgebra A] :
    KirchbergDerivationCriterion.{u,v} A := by
  intro _ H _ _ _ π
  exact similarityTheorem A H π

end KadisonSimilarity

end

end OAI
