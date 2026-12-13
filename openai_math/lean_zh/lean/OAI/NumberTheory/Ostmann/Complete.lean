import OAI.NumberTheory.Ostmann.MainWithoutQuadraticSieve
import OAI.NumberTheory.Ostmann.ZeroDensity.ComplexDensityProof
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # Ostmann 的逆 Goldbach 定理

利用二次大筛与精确的特征零点密度估计，既可导出两个加数集
均无限时的矛盾，也可证明渐近不可分解性。
-/

namespace Ostmann

/-- 定理 2.3 表明，两个无限的非负整数集的和集不可能在某个有限初始区间
之外与素数集一致。 -/
theorem twoInfiniteSummandsImpossible : TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_quadratic_sieve publishedComplexZeroDensity

/-- 定理 1.1 表明，任意两个非平凡非负整数集的和集与素数集的
对称差均为无限集。 -/
theorem inverseGoldbach : InverseGoldbach :=
  inverseGoldbach_without_quadratic_sieve publishedComplexZeroDensity

end Ostmann

end OAI
