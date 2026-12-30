import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AdelicData
import Mathlib.Topology.Algebra.Module.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 阿代尔系数的拓扑 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AdelicCoefficientTopology

noncomputable section

/-! 指定的有限阿代尔系数拓扑是在其实际有理基下的有限乘积拓扑。
对这个拓扑，加法和标量作用都是连续的，
而有限线性组合给出从有理数域的有限阿代尔环
出发的连续映射。 -/

open scoped TensorProduct _root_.Topology

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E]

def finiteCoefficientCoordinates : AdelicData.FiniteCoefficients E ≃ₗ[AdelicData.RationalFiniteAdeles]
    (Fin (Module.finrank ℚ E) → AdelicData.RationalFiniteAdeles) :=
  ((Module.finBasis ℚ E).baseChange AdelicData.RationalFiniteAdeles).equivFun

theorem finiteCoefficientCoordinates_continuous : Continuous (finiteCoefficientCoordinates E) :=
  continuous_induced_dom

instance finiteCoefficientTopologicalAddGroup : IsTopologicalAddGroup (AdelicData.FiniteCoefficients E) :=
  isTopologicalAddGroup_induced (finiteCoefficientCoordinates E).toAddEquiv

instance finiteCoefficientContinuousSMul : ContinuousSMul AdelicData.RationalFiniteAdeles (AdelicData.FiniteCoefficients E) :=
  continuousSMul_induced (finiteCoefficientCoordinates E)

variable {E}

theorem finite_adele_linear_combination_continuous {I : Type*} [Fintype I]
    (v : I → NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE (AdelicData.FiniteCoefficients E)) :
    Continuous (fun c : I → AdelicData.RationalFiniteAdeles => ∑ i, c i • v i) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).smul continuous_const

theorem finiteCoefficientLinearMap_continuous {W : Type*} [AddCommGroup W]
    [Module AdelicData.RationalFiniteAdeles W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul AdelicData.RationalFiniteAdeles W] (f : AdelicData.FiniteCoefficients E →ₗ[AdelicData.RationalFiniteAdeles] W) :
    Continuous f := by
  let b := (Module.finBasis ℚ E).baseChange AdelicData.RationalFiniteAdeles
  have he : (fun x => ∑ i, b.equivFun x i • f (b i)) = f := by
    funext x
    exact (Finset.sum_congr rfl (fun i _ => (f.map_smul (b.equivFun x i) (b i)).symm)).trans
      ((map_sum f (fun i => b.equivFun x i • b i) Finset.univ).symm.trans
        (congrArg f (b.sum_equivFun x)))
  rw [← he]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (finiteCoefficientCoordinates_continuous E)).smul continuous_const

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AdelicCoefficientTopology
