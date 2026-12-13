import OAI.Algebra.Finitistic.Encoding.RelationBasisCoefficients
import OAI.Algebra.Finitistic.Selection.SelectionEncoding
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RelationBasisAction
open QuadraticEncoding RelationBasisCoefficients
universe u v
variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {d t : ℕ} (P : Relations k d t) (x : Fin d → R)

/-- 指定箭头按单位元作用，随后各箭头按原有生成元作用。 -/
def arrow : Fin (d+1) → R := Fin.cases 1 x

/-- 在原代数中对长度为二的路径 b a 求值。 -/
def pathValue : Paths k d →ₗ[k] R :=
  (pathBasis (k := k) (d := d)).constr k (fun ba => arrow x ba.1 * arrow x ba.2)

@[simp] theorem pathValue_basis (b a : Fin (d+1)) :
    pathValue x (basis b ⊗ₜ[k] basis a) = arrow x b * arrow x a := by
  have hb : (pathBasis (k := k) (d := d)) (b,a) = basis b ⊗ₜ[k] basis a := by
    simp [pathBasis,basis]
  rw [← hb]
  exact (pathBasis (k := k) (d := d)).constr_basis k _ (b,a)

variable (hx : ∀ j, (∑ h, ∑ l, P.quadratic j h l • (x h * x l)) +
  (∑ h, P.linear j h • x h) + P.constant j • (1 : R) = 0)

include hx in
/-- 整个关系空间都映为零，包括选定的每个线性无关的基向量。 -/
theorem relationSpace_le_kernel : relationSpace P ≤ (pathValue x).ker := by
  apply Submodule.span_le.2
  rintro z (⟨h,rfl⟩ | ⟨j,rfl⟩)
  · change pathValue x (commutation h) = 0
    simp [commutation,arrow]
  · change pathValue x (homogenized P j) = 0
    simpa only [homogenized,map_add,map_sum,map_smul,pathValue_basis,arrow,
      Fin.cases_zero,Fin.cases_succ,one_mul,mul_one] using hx j

include hx in
/-- 固定图表提升定理所用的精确齐次系数方程。 -/
theorem basis_action_relation (r : RelationIndex P) :
    (∑ a, ∑ b, basisCoefficient P r a b • (arrow x b * arrow x a)) = 0 := by
  have hz := relationSpace_le_kernel P x hx (RelationSequence.relationBasis P r).property
  change pathValue x (RelationSequence.relationBasis P r).val = 0 at hz
  rw [← expansion P (RelationSequence.relationBasis P r)] at hz
  simpa only [map_sum,map_smul,pathValue_basis,basisCoefficient] using hz

/-- 选定的具体代数满足线性无关的关系基所给出的全部方程。 -/
theorem encoding_basis_action (E : SelectionEncoding.Encoding k R) (r : RelationIndex E.relations) :
    (∑ a, ∑ b, basisCoefficient E.relations r a b •
      (arrow (SelectionEncoding.generator E) b * arrow (SelectionEncoding.generator E) a)) = 0 :=
  basis_action_relation E.relations (SelectionEncoding.generator E)
    (SelectionEncoding.generator_relations E) r
end LittleFinitistic.RelationBasisAction

end

end OAI
