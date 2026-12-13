import OAI.Algebra.Finitistic.Bar.MultibarBlocks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
namespace DerivedBar.Multibar


/-- 在第 j 块加入一个 D 槽位。每个非零块微分都从这样的元组出发。 -/
def increment : (r : ℕ) → Blocks r → Fin (r+1) → Blocks r
  | 0, i, _ => Nat.succ i
  | r+1, (i, tail), j =>
      Fin.cases (i+1, tail) (fun j => (i, increment r tail j)) j

/-- 严格位于第 j 块之前的 D 元素个数，即通常的总复形偏移量。 -/
def blockOffset : (r : ℕ) → Blocks r → Fin (r+1) → ℕ
  | 0, _, _ => 0
  | r+1, (i, tail), j => Fin.cases 0 (fun j => i + blockOffset r tail j) j

/-- 任意块中的非零面映射都使次数下降一。 -/
theorem total_increment (r : ℕ) (b : Blocks r) (j : Fin (r+1)) :
    total r (increment r b j) = total r b + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (i+1) + total r tail = i + total r tail + 1
      omega
    · change i + total r (increment r tail j) = i + total r tail + 1
      rw [ih]
      omega

/-- 面映射从第 j 块中去掉一个 D 槽位时，指数的改变量为 r-j。 -/
theorem exponent_increment (r : ℕ) (b : Blocks r) (j : Fin (r+1)) :
    exponent r (increment r b j) = exponent r b + (r-j.val) := by
  induction r with
  | zero => simp [exponent]
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (r+1) * (i+1) + exponent r tail = (r+1) * i + exponent r tail + (r+1)
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · change (r+1) * i + exponent r (increment r tail j) =
        (r+1) * i + exponent r tail + ((r+1) - (j.val+1))
      rw [ih]
      omega

/-- 对每个带符号的块面映射，两边实际的标量系数相等。
左边先重新缩放，再乘以移位后的多重 bar 符号。
右边先乘以绝对 bar 符号，再应用目标上的缩放。
`ell` 是局部 bar 面映射的编号，偏移量 `blockOffset` 计算此前 D 槽位的个数。 -/
theorem face_sign {k : Type*} [Field k] (r : ℕ) (b : Blocks r)
    (j : Fin (r+1)) (ell : ℕ) :
    (-1 : k)^(exponent r (increment r b j)) *
        (-1 : k)^(r + blockOffset r b j + ell) =
      (-1 : k)^(j.val + blockOffset r b j + ell) * (-1 : k)^(exponent r b) := by
  rw [exponent_increment, ← pow_add, ← pow_add]
  have hj : j.val ≤ r := by omega
  have he : exponent r b + (r-j.val) + (r + blockOffset r b j + ell) =
      j.val + blockOffset r b j + ell + exponent r b + 2*(r-j.val) := by omega
  rw [he, pow_add, pow_mul]
  simp

/-- 增加首块的长度。 -/
def leadingBase : (r : ℕ) → Blocks r → Blocks r
  | 0, i => Nat.succ i
  | _+1, (i, tail) => (i+1, tail)

@[simp] theorem pattern_leadingBase (r : ℕ) (b : Blocks r) :
    pattern r (leadingBase r b) = false :: pattern r b := by
  cases r with
  | zero => exact List.replicate_succ
  | succ r => rcases b with ⟨i, tail⟩
              simp [leadingBase, pattern, List.replicate_succ]

/-- 将任意字唯一地解析为相继出现的 D 块。 -/
def parse : (p : List Bool) → Blocks (count p)
  | [] => (0 : ℕ)
  | false :: p => leadingBase (count p) (parse p)
  | true :: p => (0, parse p)

/-- 每个 D/X 字都可用块长描述，其中允许长度为零的块。 -/
@[simp] theorem pattern_parse (p : List Bool) : pattern (count p) (parse p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;> simp [parse, count, pattern, ih]

/-- 总次数有界的块指标构成有限类型。 -/
theorem finite_bounded (r m : ℕ) : Finite {b : Blocks r // total r b ≤ m} := by
  induction r with
  | zero =>
    exact Finite.of_injective (fun b => (⟨b.val, Nat.lt_succ_of_le b.property⟩ : Fin (m+1)))
      (fun a b h => Subtype.ext (Fin.mk.inj h))
  | succ r ih =>
    have := ih
    let f : {b : Blocks (r+1) // total (r+1) b ≤ m} →
        Fin (m+1) × {b : Blocks r // total r b ≤ m} := fun b =>
      (⟨b.val.1, by have h := b.property; change b.val.1 + total r b.val.2 ≤ m at h; omega⟩,
       ⟨b.val.2, by have h := b.property; change b.val.1 + total r b.val.2 ≤ m at h; omega⟩)
    apply Finite.of_injective f
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.mk.inj (congrArg Prod.fst h)
    · exact congrArg Subtype.val (congrArg Prod.snd h)

/-- 固定 r 后，多重 bar 复形在每个总次数上只用有限多个块张量。 -/
theorem finite_degree (r n : ℕ) : Finite {b : Blocks r // r + total r b = n} := by
  have := finite_bounded r n
  exact Finite.of_injective
    (fun b : {b : Blocks r // r + total r b = n} =>
      (⟨b.val, by have h := b.property; omega⟩ : {b : Blocks r // total r b ≤ n}))
    (fun a b h => Subtype.ext (congrArg (fun x : {b : Blocks r // total r b ≤ n} => x.val) h))
end DerivedBar.Multibar

end OAI
