import OAI.NumberTheory.DirichletL.Foundation
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# Dirichlet L 函数在实部大于八分之七的区域内的非消失性

主要结论表明，Dirichlet L 函数在半平面
`7 / 8 < re s` 内除去主特征在 `s = 1` 处的极点后没有零点。
由此推出 Riemann ζ 函数相应的非消失性结论。
-/

namespace DirichletCharacter
open scoped _root_.DirichletCharacter

/-- 在实部大于 `7 / 8` 的区域内，除去主特征在 `1` 处的极点后，
Dirichlet L 函数处处非零。 -/
theorem LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    _root_.DirichletCharacter.LFunction χ s ≠ 0 :=
  SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero
    q (NeZero.ne q) χ s hs hpole

end DirichletCharacter

/-- Riemann ζ 函数在实部大于 `7 / 8` 的区域内处处非零。 -/
theorem riemannZeta_ne_zero_of_seven_eighths_lt_re
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) : riemannZeta s ≠ 0 :=
  SevenEighths.ProbeFinalAssemblyUnconditional.zeta_nonzero s hs

end OAI
