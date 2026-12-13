import OAI.Algebra.Finitistic.Encoding.PathBasisIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RelationPathCoordinates
open QuadraticEncoding RelationBasisCoefficients
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

abbrev coordinates : Paths k d ≃ₗ[k] (Fin (d+1) → Arrows k d) :=
  TensorProduct.piScalarRight k k (Arrows k d) (Fin (d+1))

/-- 实际关系的系数矩阵，按先经过的箭头分组。 -/
theorem relation_coordinate (r : relationSpace P) (a : Fin (d+1)) :
    coordinates (r : Paths k d) a = ∑ b, coefficient P r a b • basis b := by
  have h := congrArg (fun z : Paths k d => coordinates z a) (expansion P r)
  simpa [coordinates,TensorProduct.piScalarRightHom_tmul,Finset.sum_apply,
    basis,Pi.single_apply] using h.symm

/-- 实际选取的线性无关关系基的系数恰好就是原稿中的 q 系数。 -/
theorem basis_coordinate (r : RelationIndex P) (a : Fin (d+1)) :
    coordinates ((RelationSequence.relationBasis P r : relationSpace P) : Paths k d) a =
      ∑ b, basisCoefficient P r a b • basis b :=
  relation_coordinate P (RelationSequence.relationBasis P r) a
end LittleFinitistic.RelationPathCoordinates

end

end OAI
