import OAI.Computability.VPVNP.FamilyResult
import OAI.Computability.VPVNP.FixedPaperPairCompiler
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 在每个域上的分离

式 (1.1) 的显式族在 `explicit_complete_family` 中处理。
这里用固定的压缩对编译器完成对角论证。
对每个指数和特征，在选定系数域之前
就已选定长度阈值。
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u

/-- 定理 1.1 给出的精确算术电路的一致下界。 -/
theorem separation_lower_bound :
    ∀ C : ℕ, 1 ≤ C → ∀ q : ℕ, ∃ N, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      n ^ C < circuitSize (MvPolynomial.map (Int.castRingHom F) (P n)) := by
  apply FixedProgramDiagonal.uniform_of_pair_compilers
  intro C _ q K _ _ _ _ S B _
  exact FixedProgramDiagonal.Program.paperPairCompiler B C

/-- 成对变量上的这个族在每个域上都能分离这两个非一致复杂性类。 -/
theorem vp_ne_vnp (F : Type u) [Field F] :
    (IsVP : Family F (fun n => Fin n × Bool) → Prop) ≠ IsVNP :=
  vp_ne_vnp_of_uniform_P separation_lower_bound F

/-- 推论 1.2，涉及有向哈密顿回路多项式，以及特征不为二时的积和式。 -/
theorem corollary12 (q C : ℕ) :
    ∃ N, ∀ m ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      m ^ C < circuitSize (hamiltonianCyclePolynomial F m) ∧
        (q ≠ 2 → m ^ C < circuitSize (permanentPolynomial F m)) :=
  corollary12_of_uniform_P separation_lower_bound q C

end VPVNP
end Computability
end OAI
