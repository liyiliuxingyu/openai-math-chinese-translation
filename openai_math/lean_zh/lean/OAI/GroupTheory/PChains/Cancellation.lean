import OAI.GroupTheory.PChains.Basic
import OAI.GroupTheory.PChains.FinsetCancellation
import OAI.Combinatorics.Order.StrictChains
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 利用正规 p 子群进行消去，即 OpenAI 的论文 *Alperin 权猜想的分块形式* 中的辅助引理
`lem:pcore-cancellation`。 -/

namespace PCoreCancellation

variable {X : Type*} [Group X] [Fintype X]

noncomputable local instance : Fintype (Subgroup X) :=
  Fintype.ofInjective (fun H : Subgroup X => (H : Set X)) SetLike.coe_injective

/-- 通过严格递增的枚举，将实际的子群链与相应的由 `J` 正规化的
非平凡 p 子群的严格递增链一一对应。 -/
noncomputable def chainEquiv (p : ℕ) (J : Subgroup X) :
    Chain p J ≃ FiniteChain.StrictChain (Allowed p J) where
  toFun l := ⟨l.val, l.property.1, fun Q hQ =>
    ⟨(l.property.2.1 Q hQ).1, (l.property.2.1 Q hQ).2,
      (stabilizer_condition J l.val).mp l.property.2.2 Q hQ⟩⟩
  invFun l := ⟨l.val, l.property.1,
    (fun Q hQ => ⟨(l.property.2 Q hQ).1, (l.property.2 Q hQ).2.1⟩),
    (stabilizer_condition J l.val).mpr
      (fun Q hQ => (l.property.2 Q hQ).2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 若 p 核非平凡，则对由 `J` 正规化的非平凡 p 子群构成的
严格递增列表求和时，各项相消。 -/
theorem strict_list_pcore_cancellation (p : ℕ) [Fact p.Prime] (J : Subgroup X)
    (hc : pCore p J ≠ ⊥) :
    (∑ l : FiniteChain.StrictChain (Allowed p J), (-1 : ℤ) ^ l.val.length) = 0 := by
  classical
  rw [FiniteChain.strict_list_weight_eq]
  exact pcore_cancellation p J hc

/-- 若 `J` 的 p 核非平凡，则对以平凡子群为起点且在 `J` 作用下保持不变的
严格递增 p 子群链求得的带符号和为零。 -/
theorem cancellation (p : ℕ) [Fact p.Prime] (J : Subgroup X)
    (hc : pCore p J ≠ ⊥) :
    (∑ l : Chain p J, (-1 : ℤ) ^ l.val.length) = 0 := by
  classical
  have he : (∑ l : Chain p J, (-1 : ℤ) ^ l.val.length) =
      ∑ l : FiniteChain.StrictChain (Allowed p J), (-1 : ℤ) ^ l.val.length := by
    apply Fintype.sum_equiv (chainEquiv p J)
    intro l
    rfl
  rw [he]
  exact strict_list_pcore_cancellation p J hc

theorem weight_eq_zero (p : ℕ) [Fact p.Prime] (J : Subgroup X)
    (hc : pCore p J ≠ ⊥) : weight p J = 0 :=
  cancellation p J hc

end PCoreCancellation

end OAI
