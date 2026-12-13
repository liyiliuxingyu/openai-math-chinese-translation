import OAI.Algebra.Modules.ElementaryDivisorsExistenceLinear
import Lean.Util.CollectAxioms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 初等因子 -/

namespace OAI.Algebra.Modules.ElementaryDivisors

/-!
# ElementaryDivisors 中离散赋值环上格的初等因子

这里证明的四个声明与 Statements/ElementaryDivisors.lean 中的声明类型相同。
证明使用了 Mathlib 中主理想整环上的对角化与清分母方法，并利用
行列式展开中的一个单位排列项证明唯一性。再通过变换整基
得到矩阵形式的结论。未导入任何仅占位的命题声明。
-/

open scoped BigOperators

variable {R K : Type*}
  [CommRing R] [hDomain : IsDomain R] [hDVR : IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [hFraction : IsFractionRing R K]

/-- 两个满秩格的同时初等因子标准形。 -/
theorem lattices_elementary_divisors
    {n : ℕ} (π : R) (hπ : Irreducible π)
    (L M : Submodule R (Fin n → K))
    [Submodule.IsLattice K L] [Submodule.IsLattice K M] :
    ∃! a : Fin n → ℤ,
      Monotone a ∧
      ∃ e : Module.Basis (Fin n) K (Fin n → K),
        L = Submodule.span R (Set.range fun i => e i) ∧
        M = Submodule.span R
          (Set.range fun i =>
            (algebraMap R K π) ^ (a i) • e i) := by
  exact ElementaryDivisorsExistenceLinear.Construction.lattices_elementary_divisors π hπ L M

/-- 整 GL₃ 双陪集的唯一有序代表元。 -/
theorem gl3_smith_normal_form
    (π : R) (hπ : Irreducible π)
    (g : Matrix.GeneralLinearGroup (Fin 3) K) :
    ∃! a : Fin 3 → ℤ,
      Monotone a ∧
      ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R,
        g.val =
          U.val.map (algebraMap R K) *
          Matrix.diagonal (fun i => (algebraMap R K π) ^ (a i)) *
          V.val.map (algebraMap R K) := by
  exact ElementaryDivisorsExistenceLinear.Construction.gl3_smith_normal_form π hπ g

/-- 若行列式为单位，则可通过整基变换将它调整为一，
同时保持列向量张成的格不变。 -/
theorem gl3_determinant_unit_adjustment
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (hdet : ∃ u : Rˣ,
      g.val.det = algebraMap R K (u : R)) :
    ∃ U : Matrix.GeneralLinearGroup (Fin 3) R,
      (g.val * U.val.map (algebraMap R K)).det = 1 := by
  exact ElementaryDivisorsExistenceLinear.Construction.gl3_determinant_unit_adjustment g hdet

/-- 整 SL₃ 双陪集具有唯一的有序指数三元组，
其三个指数之和为零。 -/
theorem sl3_smith_normal_form
    (π : R) (hπ : Irreducible π)
    (g : Matrix.SpecialLinearGroup (Fin 3) K) :
    ∃! a : Fin 3 → ℤ,
      Monotone a ∧
      (∑ i, a i) = 0 ∧
      ∃ U V : Matrix.SpecialLinearGroup (Fin 3) R,
        (g : Matrix (Fin 3) (Fin 3) K) =
          (U : Matrix (Fin 3) (Fin 3) R).map (algebraMap R K) *
          Matrix.diagonal (fun i => (algebraMap R K π) ^ (a i)) *
          (V : Matrix (Fin 3) (Fin 3) R).map (algebraMap R K) := by
  exact ElementaryDivisorsExistenceLinear.Construction.sl3_smith_normal_form π hπ g

end OAI.Algebra.Modules.ElementaryDivisors
