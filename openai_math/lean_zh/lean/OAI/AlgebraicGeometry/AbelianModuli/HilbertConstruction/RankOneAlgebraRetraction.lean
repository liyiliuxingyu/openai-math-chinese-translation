import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Equiv.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 秩一代数的收缩映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RankOneAlgebraRetraction

noncomputable section

/-! 若一个模能嵌入其系数环，且有一个线性泛函在指定元素上取值为一，则该元素生成这个模。对于单位映射有线性收缩映射的代数，这样的嵌入迫使每个元素都是标量。 -/

universe u v

theorem linear_splitElement_spans {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (v : M) (σ φ : M →ₗ[R] R) (hσ : σ v = 1) (hφ : Function.Injective φ) (x : M) :
    x = σ x • v := by
  have hc : φ v • x = φ x • v := by
    apply hφ
    simp only [LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hs : φ v * σ x = φ x := by
    have H := congrArg σ hc
    simpa only [LinearMap.map_smul, smul_eq_mul, hσ, mul_one] using H
  apply hφ
  rw [LinearMap.map_smul, smul_eq_mul]
  exact hs.symm.trans (mul_comm _ _)

theorem algebraMap_bijective_of_linearEmbedding {R : Type u} [CommRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    (σ φ : A →ₗ[R] R) (hσ : σ 1 = 1) (hφ : Function.Injective φ) :
    Function.Bijective (algebraMap R A) := by
  have hs (r : R) : σ (algebraMap R A r) = r := by
    have H := σ.map_smul r (1 : A)
    simpa only [Algebra.smul_def, mul_one, hσ, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] using H
  refine ⟨Function.LeftInverse.injective hs, fun x => ?_⟩
  refine ⟨σ x, ?_⟩
  have H := linear_splitElement_spans (1 : A) σ φ hσ hφ x
  simpa only [Algebra.smul_def, mul_one] using H.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RankOneAlgebraRetraction
