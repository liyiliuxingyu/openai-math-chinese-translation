/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Orientation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

namespace OAI.LinearAlgebra.Foundations.ComplexOrientation

open _root_.Complex

/-!
# 复向量空间的定向

每个复线性自同构都保持其底层实向量空间的两种实定向中的
任意一种。本文件由行列式的范数公式证明此事实，并定义 `Fin n → ℂ`
的标准定向，其中实部与虚部的基向量交错排列。

一般的定向保持定理用 mathlib 的 `Orientation` 表述。特别地，
它为构造 [mathlib4 PR #35376](https://github.com/leanprover-community/mathlib4/pull/35376) 中提出的常符号
`Manifold.OrientationLift` 提供了所需的线性代数结论。具体而言，
将全纯切坐标变换与一个复线性同构限制标量所得的实线性同构
等同后，对行列式的正性结论应用
`Manifold.OrientationLift.compatible_of_det`。
-/

noncomputable section

namespace Complex
open _root_.Complex

/-- `Fin n → ℂ` 的实维数为 `2 * n`，这里采用
`Manifold.OrientationLift` 所需的形式。 -/
instance piOrientationFinrankFact (n : ℕ) :
    Fact (Fintype.card (Fin (n * 2)) = Module.finrank ℝ (Fin n → ℂ)) :=
  ⟨by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]⟩

/-- `Fin n → ℂ` 的标准实基，按如下次序排列
`(re z 0, im z 0, re z 1, im z 1, ...)`。

先将函数空间的标准复基与 `basisOneI` 复合，
再用 `finProdFinEquiv` 对所得乘积基重新编号。
-/
def piBasisOneI (n : ℕ) : Module.Basis (Fin (n * 2)) ℝ (Fin n → ℂ) :=
  (basisOneI.smulTower' (Pi.basisFun ℂ (Fin n))).reindex finProdFinEquiv

/-- 对于 `n ∈ ℕ`，此连续实线性同构 `ℂ^n ≅ ℝ^{2n}` 将 `(z_0,…,z_{n-1})` 送至
`(Re z_0,Im z_0,…,Re z_{n-1},Im z_{n-1})`。这些坐标按有序实基
`(e_0,i e_0,…,e_{n-1},i e_{n-1})` 排列。 -/
def piCoordCLE (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin (n * 2) → ℝ) :=
  (piBasisOneI n).equivFunL



end Complex

end

end OAI.LinearAlgebra.Foundations.ComplexOrientation
