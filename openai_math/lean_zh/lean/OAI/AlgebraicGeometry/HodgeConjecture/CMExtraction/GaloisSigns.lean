import OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.Definitions
import OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.ScalarTrace
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Galois 符号 -/

namespace OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.GaloisSigns.CM

noncomputable section

/-! CMExtraction 的命题陈述，其证明由已完成的形式化给出。 -/

open scoped TensorProduct Classical

/-- CMExtraction 表明，全纯 theta 类确定了各共轭的符号，
且可利用有理 Hodge 映射从其活跃特征子空间中提取 CM 部分。 -/
theorem cm_extraction_from_galois_conjugate_hodge_signs
    (E K : IntermediateField ℚ ℂ)
    [NumberField E] [IsGalois ℚ E] [NumberField.IsCMField E]
    [NumberField K] [IsGalois ℚ K]
    (v : ComplexMultiplication.OddSignSwitch.CM.OddSignPattern (fun τ : Gal(E/ℚ) => ComplexMultiplication.GaloisSigns.CM.CMCoefficientField.conjugation E * τ))
    (hv : v.val 1 = true)

    -- K 包含各嵌入的像以及活跃投影算子的系数。
    (hK : ∀ τ : E →ₐ[ℚ] ℂ, τ.fieldRange ≤ K)
    (res : Gal(K/ℚ) → Gal(E/ℚ))
    (hres : ∀ σ,
      ComplexMultiplication.EmbeddingCoefficientField.CM.galoisCoefficientEmbedding K E hK σ
          (ComplexMultiplication.GaloisCMType.CM.CMCoefficientField.galoisEmbeddingEquiv E 1) =
        ComplexMultiplication.GaloisCMType.CM.CMCoefficientField.galoisEmbeddingEquiv E (res σ))

    -- 环境空间的有理 Betti 上同调及其 Hodge 结构。
    (V : Type*) [AddCommGroup V] [Module ℚ V]
    (H : ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure V)

    -- I 为 theta 类中出现的活跃射影参数的指标集。
    (I Φ : Type*) [Fintype I]
    (theta : Φ → ComplexMultiplication.WeightOne.CM.Complexification V)
    (P : I → Module.End ℂ (ComplexMultiplication.WeightOne.CM.Complexification V))
    (A : I → Submodule K (K ⊗[ℚ] V))
    (hprojector : ∀ i, (P i).comp (P i) = P i)
    (hcoeff : ∀ i,
      LinearMap.range (P i) = Definitions.CM.conjugateSpace K (A i) 1)
    (hHodge : ∀ i, P i ∈ ComplexMultiplication.Hodge.MapDescent.CM.hodgeHomSubspace H H)
    (htheta : ∀ φ, theta φ ∈ H.holomorphic)
    (hoccurs : ∀ i, ∃ φ, P i (theta φ) ≠ 0)
    (hdecompose : ∀ φ, ∑ i, P i (theta φ) = theta φ)

    -- 由斜率计算得到的两种可能的定向。
    (s : I → ℚ)
    (hextreme : ∀ i, s i = -3 / 2 ∨ s i = 3 / 2)
    -- 确定定向之前的 ExtremeSlopes 与等式 (6)。
    (hExtremeSlopes : ∀ i σ,
      let slope : ℚ :=
        1 / 2 - (ComplexMultiplication.SignSwitch.CM.signValue (v.val (res σ)) : ℚ) * s i / 3
      (slope = 1 →
        Definitions.CM.conjugateSpace K (A i) σ ≤ H.holomorphic) ∧
      (slope = 0 →
        Definitions.CM.conjugateSpace K (A i) σ ≤ H.antiholomorphic))

    -- 将环境空间的上同调限制到选定的分支。
    (B : Type*) [AddCommGroup B] [Module ℚ B]
    (HB : ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure B)
    (restrict : V →ₗ[ℚ] B)
    (hrestrict : ComplexMultiplication.WeightOne.CM.IsHodgeMap H HB restrict) :

    -- 原有的全纯性将斜率确定为 1，因而确定了定向。
    (∀ i, s i = -3 / 2) ∧

    -- 每个经标量共轭得到的活跃空间都具有指定的 Hodge 型。
    (∀ i σ,
      (v.val (res σ) = true →
        Definitions.CM.conjugateSpace K (A i) σ ≤ H.holomorphic) ∧
      (v.val (res σ) = false →
        Definitions.CM.conjugateSpace K (A i) σ ≤ H.antiholomorphic)) ∧

    -- 对每个代数 Betti 向量，存在支集在 id 直线上的相应映射，
    -- 这些映射属于有理 Hodge 映射在标量扩张后张成的空间。
    (∀ i (x : K ⊗[ℚ] V), x ∈ A i →
      ∃ f : ComplexMultiplication.WeightOne.CM.Complexification E →ₗ[ℂ] ComplexMultiplication.WeightOne.CM.Complexification V,
        f ∈ ComplexMultiplication.Hodge.MapDescent.CM.rationalHodgeMapSpan (ComplexMultiplication.GaloisCMType.CM.CMCoefficientField.hodgeStructure E v) H ∧
        ∀ τ : Gal(E/ℚ),
          f (ComplexMultiplication.EmbeddingDecomposition.CM.embeddingVector E (ComplexMultiplication.GaloisCMType.CM.CMCoefficientField.galoisEmbeddingEquiv E τ)) =
            if τ = 1 then ComplexMultiplication.EmbeddingCoefficientField.CM.coefficientInclusion K V x else 0) ∧

    -- 代数向量张成整个复活跃特征子空间。
    (∀ i, LinearMap.range (P i) ≤ Definitions.CM.cmIdSpan E v H) ∧

    -- 将 theta 类限制到所选分支后，仍能提取 CM 部分。
    (∀ φ, restrict.baseChange ℂ (theta φ) ∈ Definitions.CM.cmIdSpan E v HB) := by
  exact SameTestProjector.cm_extraction_from_galois_conjugate_hodge_signs
    E K v hv hK res hres V H
    (ScalarTrace.scalarTraceInput_of_numberField K (E →ₗ[ℚ] V))
    I Φ theta P A hprojector hcoeff hHodge htheta hoccurs hdecompose s hextreme hExtremeSlopes
    B HB restrict hrestrict

end

end OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.GaloisSigns.CM
