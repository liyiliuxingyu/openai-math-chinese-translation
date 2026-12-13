import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Sum
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace ExternalTensor.Binomial

/-- 一个分支记录迭代过程中对两个直和项所作的选择。 -/
def Branch : ℕ → Type
  | 0 => Unit
  | n + 1 => Branch n ⊕ Branch n

instance branchFintype : (n : ℕ) → Fintype (Branch n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := branchFintype n; inferInstanceAs (Fintype (Branch n ⊕ Branch n))

def weight : {n : ℕ} → Branch n → ℕ
  | 0, _ => 0
  | _ + 1, .inl x => weight x
  | _ + 1, .inr x => weight x + 1

theorem weight_le : ∀ {n : ℕ} (x : Branch n), weight x ≤ n
  | 0, _ => Nat.le_refl _
  | _n + 1, .inl x => Nat.le_succ_of_le (weight_le x)
  | _n + 1, .inr x => Nat.succ_le_succ (weight_le x)

/-- 左分支的权重为零当且仅当原分支的权重为零。 -/
def zeroFiber (n : ℕ) : {x : Branch (n+1) // weight x = 0} ≃
    {x : Branch n // weight x = 0} where
  toFun x := match x with
    | ⟨.inl x, h⟩ => ⟨x, h⟩
    | ⟨.inr x, h⟩ => False.elim (Nat.noConfusion h)
  invFun x := ⟨.inl x.val, x.property⟩
  left_inv x := by
    rcases x with ⟨x | x, h⟩
    · rfl
    · exact False.elim (Nat.noConfusion h)
  right_inv x := rfl

/-- 得到权重 q+1 的两种互不相交的方式给出 Pascal 递推式。 -/
def succFiber (n q : ℕ) : {x : Branch (n+1) // weight x = q+1} ≃
    ({x : Branch n // weight x = q+1} ⊕ {x : Branch n // weight x = q}) where
  toFun x := match x with
    | ⟨.inl x, h⟩ => .inl ⟨x, h⟩
    | ⟨.inr x, h⟩ => .inr ⟨x, Nat.succ.inj h⟩
  invFun x := match x with
    | .inl x => ⟨.inl x.val, x.property⟩
    | .inr x => ⟨.inr x.val, congrArg Nat.succ x.property⟩
  left_inv x := by rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv x := by cases x <;> rfl

theorem card_weight (n q : ℕ) :
    Fintype.card {x : Branch n // weight x = q} = Nat.choose n q := by
  classical
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      let : Unique {x : Branch 0 // weight x = 0} :=
        ⟨⟨⟨(), rfl⟩⟩, fun x => by rcases x with ⟨⟨⟩, h⟩; rfl⟩
      simp
    | succ q =>
      let : IsEmpty {x : Branch 0 // weight x = q+1} :=
        ⟨fun x => Nat.noConfusion x.property⟩
      simp
  | succ n ih =>
    cases q with
    | zero => rw [Fintype.card_congr (zeroFiber n), ih]; simp
    | succ q => rw [Fintype.card_congr (succFiber n q), Fintype.card_sum, ih, ih,
        Nat.choose_succ_succ, Nat.add_comm]

def degree {n : ℕ} (x : Branch n) : Fin (n+1) := ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩

def degreeFiber (n : ℕ) (q : Fin (n+1)) :
    {x : Branch n // degree x = q} ≃ {x : Branch n // weight x = q.val} :=
  Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)

def fiberFin (n : ℕ) (q : Fin (n+1)) :
    {x : Branch n // degree x = q} ≃ Fin (Nat.choose n q.val) := by
  classical
  exact Fintype.equivFinOfCardEq ((Fintype.card_congr (degreeFiber n q)).trans (card_weight n q))

/-- 按权重将分支分组，每个纤维的大小恰好等于相应的二项式系数。 -/
def groupEquiv (n : ℕ) : Branch n ≃ Σ q : Fin (n+1), Fin (Nat.choose n q.val) :=
  (Equiv.sigmaFiberEquiv (@degree n)).symm.trans (Equiv.sigmaCongrRight (fiberFin n))

@[simp] theorem groupEquiv_fst (n : ℕ) (x : Branch n) :
    (groupEquiv n x).1 = degree x := rfl
end ExternalTensor.Binomial

end

end OAI
