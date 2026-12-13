# 第 0001 批 · 论文与 Lean 入口对照

本批从第 712–748 篇及单列的《VP 与 VNP 不同》出发，按上游说明和 [formalization.yaml](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml) 追踪声明。共收录 47 个命题文件、47 份配套配置、53 个 OAI 模块及 lakefile.lean。96 条声明记录涉及 95 个不同的全名，表中链接定位到本批副本的声明行。

论文、命题和证明并非一一对应。上游第 376 组的说明涉及第 714、716、717、719 篇，其中第 719 篇须留意版本差异。未给第 720 篇指定独立的 Lean 入口。表中不推断每篇论文均已完整形式化。命题文件供比较器使用，原有占位符照录。请沿声明链接查看实现。

## 论文直接引用的模块

- 第 722 篇　[`OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw`](lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean)
- 第 723 篇　[`OAI.Hierarchy.Strict`](lean/OAI/Hierarchy/Strict.lean)
- 第 724 篇　[`OAI.Computability.VPVNP.Separation`](lean/OAI/Computability/VPVNP/Separation.lean)
- 第 725 篇　[`OAI.LinearAlgebra.FiniteFourier.Main`](lean/OAI/LinearAlgebra/FiniteFourier/Main.lean) · [`OAI.LinearAlgebra.FiniteFourier.BatchedTheorem`](lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean)
- 第 726 篇　[`OAI.Computability.NearSquareRoot.Main`](lean/OAI/Computability/NearSquareRoot/Main.lean) · [`OAI.Computability.MultitapeWeakETH.Main`](lean/OAI/Computability/MultitapeWeakETH/Main.lean) · [`OAI.Computability.MultitapeWeakETH.NearRoot`](lean/OAI/Computability/MultitapeWeakETH/NearRoot.lean)
- 第 727 篇　[`OAI.LinearAlgebra.SpectralBooks.ExactExponent`](lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean)
- 第 728 篇　[`OAI.Combinatorics.Sunflower.FixedBase`](lean/OAI/Combinatorics/Sunflower/FixedBase.lean)
- 第 729 篇　[`OAI.Optimization.LinearProgramming.Feasibility`](lean/OAI/Optimization/LinearProgramming/Feasibility.lean) · [`OAI.Optimization.LinearProgramming.Optimization`](lean/OAI/Optimization/LinearProgramming/Optimization.lean) · [`ComparatorChallenges.LinearProgramming`](lean/ComparatorChallenges/LinearProgramming.lean)
- 第 730 篇　[`OAI.Geometry.Hirsch.Main`](lean/OAI/Geometry/Hirsch/Main.lean) · [`ComparatorChallenges.Hirsch`](lean/ComparatorChallenges/Hirsch.lean)
- 单列 VP 与 VNP　[`OAI.Computability.VPVNP.ClassSeparation`](lean/OAI/Computability/VPVNP/ClassSeparation.lean)

## 第 712–719 篇所在组的部分成果

[上游第 376 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/376.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [BalancedBoxRouting](lean/ComparatorChallenges/BalancedBoxRouting.lean) | [JSON](lean/ComparatorChallenges/BalancedBoxRouting.json) | [`OAI.BoxTransport.Routing.balanced_box_routing`](lean/OAI/Analysis/BoxTransport/Routing.lean#L172) |
| [BalancedThreeStack](lean/ComparatorChallenges/BalancedThreeStack.lean) | [JSON](lean/ComparatorChallenges/BalancedThreeStack.json) | [`OAI.BalancedTransport.balanced_three_stack_realization`](lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/MainResult.lean#L12) |
| [ForcedNavierStokesComputation](lean/ComparatorChallenges/ForcedNavierStokesComputation.lean) | [JSON](lean/ComparatorChallenges/ForcedNavierStokesComputation.json) | [`OAI.BalancedTransport.balanced_three_stack_realization`](lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/MainResult.lean#L12) |
| [NavierStokesAlternating](lean/ComparatorChallenges/NavierStokesAlternating.lean) | [JSON](lean/ComparatorChallenges/NavierStokesAlternating.json) | [`OAI.AlternatingNS.alternating`](lean/OAI/MathematicalPhysics/AlternatingFlow/Main.lean#L11) |
| [NavierStokesVelocity](lean/ComparatorChallenges/NavierStokesVelocity.lean) | [JSON](lean/ComparatorChallenges/NavierStokesVelocity.json) | [`OAI.VelocityDetection.main_result`](lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MainResult.lean#L11) |
| [SolenoidalSheetPrograms](lean/ComparatorChallenges/SolenoidalSheetPrograms.lean) | [JSON](lean/ComparatorChallenges/SolenoidalSheetPrograms.json) | [`OAI.Solenoidal.sheet_theorem`](lean/OAI/MathematicalPhysics/SheetFlows/SheetProgram.lean#L15) |

## 第 721 篇

[上游第 378 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/378.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [SubexponentialSAT](lean/ComparatorChallenges/SubexponentialSAT.lean) | [JSON](lean/ComparatorChallenges/SubexponentialSAT.json) | [`OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`](lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/Final.lean#L74) |

## 第 722–728 篇及单列的 VP 与 VNP

[上游第 379 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [ArithmeticHierarchy](lean/ComparatorChallenges/ArithmeticHierarchy.lean) | [JSON](lean/ComparatorChallenges/ArithmeticHierarchy.json) | [`OAI.Hierarchy.Valiant.strict_inclusions`](lean/OAI/Hierarchy/Strict.lean#L9) |
| [ExactFourier](lean/ComparatorChallenges/ExactFourier.lean) | [JSON](lean/ComparatorChallenges/ExactFourier.json) | [`OAI.ExactFourier.main_theorem`](lean/OAI/Computability/FourierCircuit/Main.lean#L277)<br>[`OAI.LinearAlgebra.FiniteFourier.fourierComplexity`](lean/OAI/LinearAlgebra/FiniteFourier/Main.lean#L17)<br>[`OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`](lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L93) |
| [MatrixExponent](lean/ComparatorChallenges/MatrixExponent.lean) | [JSON](lean/ComparatorChallenges/MatrixExponent.json) | [`OAI.LinearAlgebra.SpectralBooks.square_exponent`](lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L11)<br>[`OAI.LinearAlgebra.SpectralBooks.dual_exponent`](lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L15)<br>[`OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`](lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L50) |
| [MultitapeWeakETH](lean/ComparatorChallenges/MultitapeWeakETH.lean) | [JSON](lean/ComparatorChallenges/MultitapeWeakETH.json) | [`OAI.Computability.MultitapeWeakETH.main_of_weakETH`](lean/OAI/Computability/MultitapeWeakETH/Main.lean#L31)<br>[`OAI.Computability.MultitapeWeakETH.optimal_exponent_of_weakETH`](lean/OAI/Computability/MultitapeWeakETH/NearRoot.lean#L11) |
| [NearSquareRootMultiplication](lean/ComparatorChallenges/NearSquareRootMultiplication.lean) | [JSON](lean/ComparatorChallenges/NearSquareRootMultiplication.json) | [`OAI.Computability.IntegerMultiplication.sub_nlogn_integer_multiplication`](lean/OAI/Computability/IntegerMultiplication/Main.lean#L13)<br>[`OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`](lean/OAI/Computability/NearSquareRoot/Main.lean#L44) |
| [Sunflower](lean/ComparatorChallenges/Sunflower.lean) | [JSON](lean/ComparatorChallenges/Sunflower.json) | [`OAI.Combinatorics.Sunflower.erdosRadoSunflower`](lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41) |
| [UniformFourier](lean/ComparatorChallenges/UniformFourier.lean) | [JSON](lean/ComparatorChallenges/UniformFourier.json) | [`OAI.PowerSaving.transform_main`](lean/OAI/Computability/FourierTransform/Main.lean#L137)<br>[`OAI.PowerSaving.convolution_main`](lean/OAI/Computability/FourierTransform/Main.lean#L141) |
| [VPVNP](lean/ComparatorChallenges/VPVNP.lean) | [JSON](lean/ComparatorChallenges/VPVNP.json) | [`OAI.Computability.VPVNP.Standalone.vp_ne_vnp`](lean/OAI/Computability/VPVNP/ClassSeparation.lean#L15) |

## 第 729–730 篇

[上游第 380 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/380.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [Hirsch](lean/ComparatorChallenges/Hirsch.lean) | [JSON](lean/ComparatorChallenges/Hirsch.json) | [`OAI.Geometry.Hirsch.main`](lean/OAI/Geometry/Hirsch/Main.lean#L36)<br>[`OAI.Geometry.Hirsch.theorem_1_1`](lean/OAI/Geometry/Hirsch/Main.lean#L50)<br>[`OAI.Geometry.Hirsch.superpolynomial_graph_diameter`](lean/OAI/Geometry/Hirsch/Main.lean#L66)<br>[`OAI.Geometry.Hirsch.graph_diameter_beats_polynomials`](lean/OAI/Geometry/Hirsch/Main.lean#L80)<br>[`OAI.Geometry.Hirsch.not_polynomialHirsch`](lean/OAI/Geometry/Hirsch/Main.lean#L106)<br>[`OAI.Geometry.Hirsch.theorem_1_2`](lean/OAI/Geometry/Hirsch/Main.lean#L111) |
| [LinearProgramming](lean/ComparatorChallenges/LinearProgramming.lean) | [JSON](lean/ComparatorChallenges/LinearProgramming.json) | [`OAI.Optimization.LinearProgramming.strongly_polynomial_feasibility`](lean/OAI/Optimization/LinearProgramming/Feasibility.lean#L13)<br>[`OAI.Optimization.LinearProgramming.strongly_polynomial_optimization`](lean/OAI/Optimization/LinearProgramming/Optimization.lean#L13) |

## 第 731–736 篇

[上游第 381 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/381.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [SmoothPoincare](lean/ComparatorChallenges/SmoothPoincare.lean) | [JSON](lean/ComparatorChallenges/SmoothPoincare.json) | [`OAI.Geometry.SmoothPoincare.smooth_dimension_four_false`](lean/OAI/Geometry/SmoothPoincare.lean#L71) |

## 第 737–744 篇

[上游第 382 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [AlgebraicIndependenceEPi](lean/ComparatorChallenges/AlgebraicIndependenceEPi.lean) | [JSON](lean/ComparatorChallenges/AlgebraicIndependenceEPi.json) | [`OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi`](lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean#L18) |
| [AlgebraicIndependenceExpPi](lean/ComparatorChallenges/AlgebraicIndependenceExpPi.lean) | [JSON](lean/ComparatorChallenges/AlgebraicIndependenceExpPi.json) | [`OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_exp_pi`](lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean#L14)<br>[`OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_add_pi_e_mul_pi`](lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean#L26) |
| [ComplexFourExponentials](lean/ComparatorChallenges/ComplexFourExponentials.lean) | [JSON](lean/ComparatorChallenges/ComplexFourExponentials.json) | [`OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm`](lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L25) |
| [ComplexLogarithms](lean/ComparatorChallenges/ComplexLogarithms.lean) | [JSON](lean/ComparatorChallenges/ComplexLogarithms.json) | [`OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms`](lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean#L16)<br>[`OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs`](lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean#L22) |
| [CurvePeriodApproximation](lean/ComparatorChallenges/CurvePeriodApproximation.lean) | [JSON](lean/ComparatorChallenges/CurvePeriodApproximation.json) | [`OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L60)<br>[`OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L68)<br>[`OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L92) |
| [CurvePeriodSubspace](lean/ComparatorChallenges/CurvePeriodSubspace.lean) | [JSON](lean/ComparatorChallenges/CurvePeriodSubspace.json) | [`OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L149)<br>[`OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186) |
| [ExponentialPowers](lean/ComparatorChallenges/ExponentialPowers.lean) | [JSON](lean/ComparatorChallenges/ExponentialPowers.json) | [`OAI.NumberTheory.Transcendence.Exponential.transcendental_two_pow_e`](lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean#L25)<br>[`OAI.NumberTheory.Transcendence.Exponential.transcendental_e_pow_e_mul_two_pow_e`](lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean#L14) |
| [FourExponentials](lean/ComparatorChallenges/FourExponentials.lean) | [JSON](lean/ComparatorChallenges/FourExponentials.json) | [`OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`](lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31)<br>[`OAI.NumberTheory.Transcendence.Exponential.two_pow_three_pow_transcendental`](lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L37) |
| [HoffmanBasis](lean/ComparatorChallenges/HoffmanBasis.lean) | [JSON](lean/ComparatorChallenges/HoffmanBasis.json) | [`OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`](lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13)<br>[`OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`](lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L22)<br>[`OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg`](lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L25) |
| [PadicLogarithms](lean/ComparatorChallenges/PadicLogarithms.lean) | [JSON](lean/ComparatorChallenges/PadicLogarithms.json) | [`OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L16)<br>[`OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L22)<br>[`OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L30)<br>[`OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L39)<br>[`OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L48)<br>[`OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`](lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L61) |
| [PadicSchanuel](lean/ComparatorChallenges/PadicSchanuel.lean) | [JSON](lean/ComparatorChallenges/PadicSchanuel.json) | [`OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`](lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L246)<br>[`OAI.NumberTheory.Transcendence.PadicSchanuel.finrank_span_discrepancy`](lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L252) |
| [PiPolynomialApproximation](lean/ComparatorChallenges/PiPolynomialApproximation.lean) | [JSON](lean/ComparatorChallenges/PiPolynomialApproximation.json) | [`OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean#L14)<br>[`OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`](lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean#L35) |
| [RiemannZetaValues](lean/ComparatorChallenges/RiemannZetaValues.lean) | [JSON](lean/ComparatorChallenges/RiemannZetaValues.json) | [`OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_seven`](lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L66)<br>[`OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_nine`](lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L74)<br>[`OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_eleven`](lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L82)<br>[`OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_odd`](lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L44)<br>[`OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.transcendental_three`](lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L92) |
| [Schanuel](lean/ComparatorChallenges/Schanuel.lean) | [JSON](lean/ComparatorChallenges/Schanuel.json) | [`OAI.NumberTheory.Transcendence.schanuel`](lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12) |
| [SchanuelDiscrepancies](lean/ComparatorChallenges/SchanuelDiscrepancies.lean) | [JSON](lean/ComparatorChallenges/SchanuelDiscrepancies.json) | [`OAI.NumberTheory.Transcendence.Schanuel.finrank_span_discrepancy`](lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L56)<br>[`OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq`](lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L67) |
| [TranscendentalExpExp](lean/ComparatorChallenges/TranscendentalExpExp.lean) | [JSON](lean/ComparatorChallenges/TranscendentalExpExp.json) | [`OAI.NumberTheory.Transcendence.Exponential.exp_exp_transcendental`](lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean#L21) |
| [ZagierMZV](lean/ComparatorChallenges/ZagierMZV.lean) | [JSON](lean/ComparatorChallenges/ZagierMZV.json) | [`OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`](lean/OAI/NumberTheory/Transcendence/MixedTate/ZagierMZV.lean#L192) |

## 第 745–747 篇

[上游第 383 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [ClassicalABC](lean/ComparatorChallenges/ClassicalABC.lean) | [JSON](lean/ComparatorChallenges/ClassicalABC.json) | [`OAI.NumberTheory.ABC.abc`](lean/OAI/NumberTheory/ABC/Main.lean#L46)<br>[`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`](lean/OAI/NumberTheory/ABC/Main.lean#L46)<br>[`OAI.NumberTheory.ABC.abc.variants.quality`](lean/OAI/NumberTheory/ABC/Main.lean#L40) |
| [EffectiveABC](lean/ComparatorChallenges/EffectiveABC.lean) | [JSON](lean/ComparatorChallenges/EffectiveABC.json) | [`OAI.NumberTheory.ABC.Effective.log_radical_bound`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L24)<br>[`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56)<br>[`OAI.NumberTheory.ABC.Effective.strict_cutoff`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L62)<br>[`OAI.NumberTheory.ABC.Effective.optimal_multiplier`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L68)<br>[`OAI.NumberTheory.ABC.Effective.primrec_maximizers`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L75)<br>[`OAI.NumberTheory.ABC.Effective.primrec_optimum`](lean/OAI/NumberTheory/ABC/Effective/Main.lean#L86) |
| [EffectiveVojta](lean/ComparatorChallenges/EffectiveVojta.lean) | [JSON](lean/ComparatorChallenges/EffectiveVojta.json) | [`OAI.NumberTheory.EffectiveVojta.Solvers.coverage`](lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean#L368)<br>[`OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`](lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean#L376)<br>[`OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct`](lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean#L387) |
| [EffectiveZilberPink](lean/ComparatorChallenges/EffectiveZilberPink.lean) | [JSON](lean/ComparatorChallenges/EffectiveZilberPink.json) | [`OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound`](lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L939)<br>[`OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing`](lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L961) |
| [MinimalFourTermException](lean/ComparatorChallenges/MinimalFourTermException.lean) | [JSON](lean/ComparatorChallenges/MinimalFourTermException.json) | [`OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`](lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean#L11) |
| [SharpHigherABC](lean/ComparatorChallenges/SharpHigherABC.lean) | [JSON](lean/ComparatorChallenges/SharpHigherABC.json) | [`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`](lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L11) |
| [TruncatedVojta](lean/ComparatorChallenges/TruncatedVojta.lean) | [JSON](lean/ComparatorChallenges/TruncatedVojta.json) | [`OAI.NumberTheory.Vojta.truncated_height_inequality`](lean/OAI/NumberTheory/Vojta/Main.lean#L45)<br>[`OAI.NumberTheory.Vojta.height_bound_on_open`](lean/OAI/NumberTheory/Vojta/Main.lean#L69)<br>[`OAI.NumberTheory.Vojta.strong_bombieri_lang`](lean/OAI/NumberTheory/Vojta/Main.lean#L97) |
| [UnboundedVojta](lean/ComparatorChallenges/UnboundedVojta.lean) | [JSON](lean/ComparatorChallenges/UnboundedVojta.json) | [`OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`](lean/OAI/NumberTheory/Vojta/Unbounded/RelativeTruncatedHeight.lean#L16) |

## 第 748 篇

[上游第 384 组说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [ExtendedRiemannHypothesis](lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean) | [JSON](lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) | [`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`](lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L24)<br>[`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`](lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179)<br>[`OAI.NumberTheory.ERH.extended_riemann_hypothesis`](lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L245) |
| [HeckeArtin](lean/ComparatorChallenges/HeckeArtin.lean) | [JSON](lean/ComparatorChallenges/HeckeArtin.json) | [`OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`](lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L30)<br>[`OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction`](lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L38) |

## 补充入口

| 命题文件 | 比较器配置 | 声明位置 |
| --- | --- | --- |
| [SmoothPoincareClearing](lean/ComparatorChallenges/SmoothPoincareClearing.lean) | [JSON](lean/ComparatorChallenges/SmoothPoincareClearing.json) | [`OAI.Geometry.SmoothPoincareClearing.smooth_dimension_four_false`](lean/OAI/Geometry/SmoothPoincareClearing.lean#L50) |
| [YamabeFamily](lean/ComparatorChallenges/YamabeFamily.lean) | [JSON](lean/ComparatorChallenges/YamabeFamily.json) | [`OAI.Yamabe.family`](lean/OAI/Yamabe/Family.lean#L15) |
