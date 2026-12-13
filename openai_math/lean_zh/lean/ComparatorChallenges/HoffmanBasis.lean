module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-- 允许空表。若非空，则各项均为正数，且末项 ≥ 2。 -/
def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

/-- 定义多重 ζ 值时的求和项。将 `m` 的每个值加一。 -/
def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

/-- 多重 ζ 值，用于容许的输入。 -/
def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m

/-- 用 `false` 表示 3，用 `true` 表示 2。 -/
def digit (b : Bool) : ℕ := if b then 2 else 3

def digits (w : List Bool) : List ℕ := w.map digit

/-- Hoffman 字的权。 -/
def weight (w : List Bool) : ℕ := (digits w).sum

/-- Hoffman 族，包含权为零的情形。 -/
def hoffman (w : List Bool) : ℂ := mzv (digits w)

variable (E : Type*) [Field E] [Algebra E ℂ]

/-- 给定权的多重 ζ 值所张成的空间。 -/
def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}

/-- 多重 ζ 值生成的 E-代数。 -/
def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

/-- Hoffman 字对应的值在所有权合在一起时构成一组基，在每个权下也分别构成一组基，
各权空间的维数由 `1 / (1 - X² - X³)` 的相应系数给出。 -/
def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)

/-- 把代数数域视为复数域的子域。 -/
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- π 与所有奇数点的 ζ 值 ζ(3), ζ(5), … 代数无关。 -/
theorem algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent ℚ̄ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) := by
  sorry

theorem hoffman_basis_rat : HoffmanBasisOver ℚ := by
  sorry

theorem hoffman_basis_alg : HoffmanBasisOver ℚ̄ := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
