import OAI.Algebra.Finitistic.Dimension.PDTor
import Mathlib.RingTheory.Jacobson.Ideal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {A : Type u} [Ring A]

/-- 对 Artin 环，由左侧定义的环根零化每个
具体的单右模。证明用到循环性与一个实际的逆元，
没有假定左右根相等的定理。 -/
theorem right_simple_annihilated [IsArtinianRing A]
    (U : Type u) [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    (a : A) (ha : a ∈ Ring.jacobson A) (u : U) : MulOpposite.op a • u=0 := by
  by_contra hv
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective Aᵐᵒᵖ hv u
  change b • (MulOpposite.op a • u) = u at hb
  have hab : -(a*b.unop) ∈ (⊥ : Ideal A).jacobson := by
    rw [Ideal.jacobson_bot]
    exact (Ring.jacobson A).neg_mem ((Ring.jacobson A).mul_mem_right b.unop ha)
  obtain ⟨z, hz⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (-(a*b.unop)) hab
  have hz1 : z * (1-a*b.unop)=1 := by
    have h : z * (-(a*b.unop)+1)-1=0 := hz
    simpa [sub_eq_add_neg, add_comm] using sub_eq_zero.mp h
  have hz2 : (1-a*b.unop)*z=1 := mul_eq_one_comm.mp hz1
  have hu : MulOpposite.op (1-a*b.unop) • u=0 := by
    simp [MulOpposite.op_sub, MulOpposite.op_mul, sub_smul, mul_smul, hb]
  have hu0 : u=0 := by
    calc
      u = MulOpposite.op ((1-a*b.unop)*z) • u := by rw [hz2, MulOpposite.op_one, one_smul]
      _ = MulOpposite.op z • (MulOpposite.op (1-a*b.unop) • u) := by
        rw [MulOpposite.op_mul, mul_smul]
      _ = 0 := by rw [hu, smul_zero]
  apply hv
  rw [hu0, smul_zero]

variable {k : Type u} [Field k] [Algebra k A] [FiniteDimensional k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
  [IsSimpleModule Aᵐᵒᵖ U]
variable (M : PDMinimal.FiniteModule k A)

/-- 与任意具体单右模的第 n 个导出张量积，就是该单模
与极小投射解消第 n 项的张量积。 -/
def simpleTorIsoTerm (n : ℕ) : Tor (k := k) U M.cat n ≅
    (tensorFunctor k A U).obj (PDMinimal.term M n).cat := by
  haveI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  exact torIsoTerm U M (right_simple_annihilated U) n
end LittleFinitistic.PDTensor

end

end OAI
