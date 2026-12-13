import OAI.Algebra.DepthFive.ExponentCardinality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335.BidegreeAverages

/-- 以有限变量集为指标的弱有序分拆。 -/
abbrev Composition (σ : Type*) [Fintype σ] (a : ℕ) :=
  {d : σ → ℕ // ∑ x, d x = a}

/-- 混合算子源空间的指数指标集。 -/
abbrev Index {σ : Type*} (isV : σ → Bool) (a b : ℕ) :=
  {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight isV) d = (a, b)}

/-- 在双齐次指数向量上对可分离函数求和，结果分解为两组弱有序分拆上的和
的乘积。这体现的是两组占用数之间的独立性，
并不意味着每组内部各个坐标之间相互独立。 -/
theorem sum_split {σ : Type*} [Fintype σ] (isV : σ → Bool) (a b : ℕ)
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑' d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) =
      (∑' v : Composition {x // isV x = true} a, f v.val) *
        (∑' u : Composition {x // ¬ isV x = true} b, g u.val) := by
  classical
  let : Fintype (Composition {x // isV x = true} a) :=
    Fintype.ofEquiv (Sym {x // isV x = true} a)
      (Sym.equivNatSumOfFintype _ _)
  let : Fintype (Composition {x // ¬ isV x = true} b) :=
    Fintype.ofEquiv (Sym {x // ¬ isV x = true} b)
      (Sym.equivNatSumOfFintype _ _)
  calc
    _ = ∑' z : Composition {x // isV x = true} a ×
        Composition {x // ¬ isV x = true} b, f z.1.val * g z.2.val :=
      (bidegreeExponentsEquiv isV a b).tsum_eq (fun z => f z.1.val * g z.2.val)
    _ = _ := by
      simp only [tsum_fintype, Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun v : Composition {x // isV x = true} a => f v.val)
        (fun u : Composition {x // ¬ isV x = true} b => g u.val)).symm

/-- `sum_split` 的归一化形式。定义域上的均匀占用数平均等于
两组弱有序分拆上均匀平均的乘积。指标集为空时，
沿用除以零得零的通常约定。 -/
theorem average_split {σ : Type*} [Fintype σ] (isV : σ → Bool) (a b : ℕ)
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑' d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) /
      (Nat.card (Index isV a b) : ℝ) =
      ((∑' v : Composition {x // isV x = true} a, f v.val) /
        (Nat.card (Composition {x // isV x = true} a) : ℝ)) *
      ((∑' u : Composition {x // ¬ isV x = true} b, g u.val) /
        (Nat.card (Composition {x // ¬ isV x = true} b) : ℝ)) := by
  rw [sum_split, Nat.card_congr (bidegreeExponentsEquiv isV a b),
    Nat.card_prod, Nat.cast_mul, div_mul_div_comm]

/-- 有限和版本，与三种有限指标类型的任意枚举方式相容
（特别是与矩阵所用的基相容）。 -/
theorem sum_split_fintype {σ : Type*} [Fintype σ] (isV : σ → Bool) (a b : ℕ)
    [Fintype (Index isV a b)]
    [Fintype (Composition {x // isV x = true} a)]
    [Fintype (Composition {x // ¬ isV x = true} b)]
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑ d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) =
      (∑ v : Composition {x // isV x = true} a, f v.val) *
        (∑ u : Composition {x // ¬ isV x = true} b, g u.val) := by
  simpa only [tsum_fintype] using sum_split isV a b f g

/-- 带有由隔板法精确计算的维数因子的平均值恒等式。 -/
theorem average_split_multichoose {σ : Type*} [Fintype σ]
    (isV : σ → Bool) (a b : ℕ)
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑' d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) /
      (((Fintype.card {x // isV x = true}).multichoose a : ℝ) *
        ((Fintype.card {x // ¬ isV x = true}).multichoose b : ℝ)) =
      ((∑' v : Composition {x // isV x = true} a, f v.val) /
        ((Fintype.card {x // isV x = true}).multichoose a : ℝ)) *
      ((∑' u : Composition {x // ¬ isV x = true} b, g u.val) /
        ((Fintype.card {x // ¬ isV x = true}).multichoose b : ℝ)) := by
  simpa only [Index, Composition, card_bidegree_exponents,
    card_homogeneous_functions, Nat.cast_mul] using average_split isV a b f g

end Problem335.BidegreeAverages

end

end OAI
