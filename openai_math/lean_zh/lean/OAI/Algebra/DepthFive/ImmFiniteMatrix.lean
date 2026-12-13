import OAI.Algebra.DepthFive.FiniteOperator
import OAI.Algebra.DepthFive.ImmFockMatrix
import OAI.Algebra.DepthFive.FockBidegreeBasis
import OAI.Algebra.DepthFive.TraceExpansion
import OAI.Algebra.DepthFive.PathInjectivity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

/-- 按层划分时的求导层数。 -/
def immLayerVCount {n : ℕ} (side : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun t => side t = true)).card

/-- 按层划分时的乘法层数。 -/
def immLayerUCount {n : ℕ} (side : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun t => side t = false)).card

/-- 有限维 IMM 算子的源指数向量。 -/
abbrev ImmSourceIndex (n : ℕ) (side : Fin n → Bool) (a b : ℕ) :=
  BidegreeIndex (fun x : Fin n × Fin n × Fin n => side x.1) a b

/-- 有限维 IMM 算子的目标指数向量。 -/
abbrev ImmTargetIndex (n : ℕ) (side : Fin n → Bool) (a b : ℕ) :=
  BidegreeIndex (fun x : Fin n × Fin n × Fin n => side x.1)
    (a - immLayerVCount side) (b + immLayerUCount side)

/-- 在经阶乘归一化的源基和目标基下表示实际的有限维 IMM 映射。 -/
def immNormalizedMatrix (n : ℕ) (side : Fin n → Bool) (a b : ℕ) :
    Matrix (ImmTargetIndex n side a b) (ImmSourceIndex n side a b) ℂ :=
  LinearMap.toMatrix
    (bidegreeComplexFockBasis (σ := Fin n × Fin n × Fin n) (fun x => side x.1) a b)
    (bidegreeComplexFockBasis (σ := Fin n × Fin n × Fin n) (fun x => side x.1)
      (a - immLayerVCount side) (b + immLayerUCount side))
    (finiteMixedOperator (K := ℂ) (σ := Fin n × Fin n × Fin n) (fun x => side x.1) a b
      (immLayerVCount side) (immLayerUCount side) (imm ℂ n))

/-- 有限归一化矩阵的每个条目都是相应 IMM 路径移位的加权和。 -/
theorem immNormalizedMatrix_apply (n : ℕ) (hn : 0 < n) (side : Fin n → Bool)
    (a b : ℕ) (e : ImmTargetIndex n side a b) (d : ImmSourceIndex n side a b) :
    immNormalizedMatrix n side a b e d =
      ∑ p : Fin (immPaths n hn).length,
        if immPathOccupation n hn (fun x => side x.1) d.1 p = e.1
        then (immPathAmplitude n hn (fun x => side x.1) d.1 p : ℂ) else 0 := by
  classical
  unfold immNormalizedMatrix
  rw [LinearMap.toMatrix_apply, bidegreeComplexFockBasis_repr]
  change (Real.sqrt (multiFactorial e.1 : ℝ) : ℂ) *
    (mixedOperator (fun x => side x.1)
        (bidegreeComponent (fun x => side x.1) (immLayerVCount side) (immLayerUCount side)
          (imm ℂ n))
        ((bidegreeComplexFockBasis (σ := Fin n × Fin n × Fin n)
          (fun x => side x.1) a b d) : MvPolynomial (Fin n × Fin n × Fin n) ℂ)).coeff e.1 = _
  rw [bidegreeComplexFockBasis_apply]
  simp only [immLayerVCount, immLayerUCount, bidegreeComponent_imm]
  rw [← complexFockBasis_repr]
  exact complexFockBasis_repr_mixedOperator_imm n hn (fun x => side x.1) d.1 e.1

/-- 有限归一化矩阵精确计算出手稿中的秩度量。 -/
theorem immNormalizedMatrix_rank (n : ℕ) (side : Fin n → Bool) (a b : ℕ) :
    (immNormalizedMatrix n side a b).rank =
      bidegreeRank (fun x => side x.1) a b
        (immLayerVCount side) (immLayerUCount side) (imm ℂ n) := by
  rw [immNormalizedMatrix, ← RankMeasure.mapRank_eq_matrixRank, finiteMixedOperator_rank]

/-- 实际的目标占据向量，对零振幅路径另设不影响结果的备用值。 -/
def immTargetShift (n : ℕ) (hn : 0 < n) (side : Fin n → Bool) (a b : ℕ)
    [Nonempty (ImmTargetIndex n side a b)]
    (d : ImmSourceIndex n side a b) (p : Fin (immPaths n hn).length) :
    ImmTargetIndex n side a b := by
  classical
  exact if h : Finsupp.weight (bidegreeWeight (fun x => side x.1))
      (immPathOccupation n hn (fun x => side x.1) d.1 p) =
        (a - immLayerVCount side, b + immLayerUCount side)
    then ⟨_, h⟩ else Classical.choice inferInstance

/-- 非零路径从不使用任意指定的备用指标。 -/
theorem immTargetShift_val_of_amplitude_ne_zero (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (a b : ℕ) [Nonempty (ImmTargetIndex n side a b)]
    (d : ImmSourceIndex n side a b) (p : Fin (immPaths n hn).length)
    (hp : immPathAmplitude n hn (fun x => side x.1) d.1 p ≠ 0) :
    (immTargetShift n hn side a b d p).1 =
      immPathOccupation n hn (fun x => side x.1) d.1 p := by
  have h := immPathOccupation_bidegree_of_amplitude_ne_zero n hn side a b d.1 d.2 p hp
  unfold immTargetShift
  split_ifs with hdegree
  · rfl
  · exact False.elim (hdegree h)

/-- 实际的归一化 IMM 矩阵就是有限加权路径移位矩阵。 -/
theorem immNormalizedMatrix_eq_pathShiftMatrix (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (a b : ℕ) [Nonempty (ImmTargetIndex n side a b)] :
    immNormalizedMatrix n side a b =
      pathShiftMatrix (immTargetShift n hn side a b)
        (fun d p => (immPathAmplitude n hn (fun x => side x.1) d.1 p : ℂ)) := by
  classical
  ext e d
  rw [immNormalizedMatrix_apply n hn side a b e d]
  unfold pathShiftMatrix
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ha : immPathAmplitude n hn (fun x => side x.1) d.1 p = 0
  · simp [ha]
  · have hs := immTargetShift_val_of_amplitude_ne_zero n hn side a b d p ha
    have he : immPathOccupation n hn (fun x => side x.1) d.1 p = e.1 ↔
        immTargetShift n hn side a b d p = e := by
      rw [Subtype.ext_iff, hs]
    simp only [he]

/-- 互异路径的非零贡献不可能到达同一占据向量。 -/
theorem immPathOccupation_injective_of_nonzero (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (d : (Fin n × Fin n × Fin n) →₀ ℕ)
    (p q : Fin (immPaths n hn).length)
    (hp : immPathAmplitude n hn (fun x => side x.1) d p ≠ 0)
    (hq : immPathAmplitude n hn (fun x => side x.1) d q ≠ 0)
    (heq : immPathOccupation n hn (fun x => side x.1) d p =
      immPathOccupation n hn (fun x => side x.1) d q) : p = q := by
  have hsp := signedOccupation_path_of_amplitude_ne_zero (fun x : Fin n × Fin n × Fin n => side x.1)
    ((immPaths n hn).get p) (immPaths_nodup n hn _ (List.get_mem _ p)) d hp
  have hsq := signedOccupation_path_of_amplitude_ne_zero (fun x : Fin n × Fin n × Fin n => side x.1)
    ((immPaths n hn).get q) (immPaths_nodup n hn _ (List.get_mem _ q)) d hq
  have hs := congrArg signedOccupation heq
  change signedOccupation (pathOccupation _ _ _) =
    signedOccupation (pathOccupation _ _ _) at hs
  rw [hsp, hsq] at hs
  have hshift := add_left_cancel hs
  apply immPaths_get_injective n hn
  apply edgeListShift_injective_of_labels side (List.finRange n) (List.nodup_finRange n)
    _ _ (immPaths_labels n hn _ (List.get_mem _ p))
    (immPaths_labels n hn _ (List.get_mem _ q))
  simpa only [edgeListShift_eq_sum, occupationShift] using hshift

/-- 若不同的有限移位发生碰撞，则其中至少一个贡献的振幅为零。 -/
theorem immTargetShift_collision_zero (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (a b : ℕ) [Nonempty (ImmTargetIndex n side a b)]
    (d : ImmSourceIndex n side a b) (p q : Fin (immPaths n hn).length)
    (hpq : p ≠ q) (hs : immTargetShift n hn side a b d p =
      immTargetShift n hn side a b d q) :
    immPathAmplitude n hn (fun x => side x.1) d.1 p = 0 ∨
      immPathAmplitude n hn (fun x => side x.1) d.1 q = 0 := by
  by_cases hp : immPathAmplitude n hn (fun x => side x.1) d.1 p = 0
  · exact Or.inl hp
  by_cases hq : immPathAmplitude n hn (fun x => side x.1) d.1 q = 0
  · exact Or.inr hq
  apply False.elim
  apply hpq
  apply immPathOccupation_injective_of_nonzero n hn side d.1 p q hp hq
  have hv := congrArg Subtype.val hs
  simpa only [immTargetShift_val_of_amplitude_ne_zero n hn side a b d p hp,
    immTargetShift_val_of_amplitude_ne_zero n hn side a b d q hq] using hv

/-- 归一化 IMM 算子的所有矩阵条目均为实数，故伴随等于转置。 -/
theorem immNormalizedMatrix_conjTranspose (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (a b : ℕ) :
    (immNormalizedMatrix n side a b).conjTranspose =
      (immNormalizedMatrix n side a b).transpose := by
  classical
  ext d e
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply,
    immNormalizedMatrix_apply n hn side a b]
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

/-- 实际 IMM 算子的 Gram 矩阵的一阶迹等于全部路径的占据总质量。 -/
theorem immNormalizedMatrix_first_trace (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (a b : ℕ) [Nonempty (ImmTargetIndex n side a b)] :
    Matrix.trace ((immNormalizedMatrix n side a b).conjTranspose *
      immNormalizedMatrix n side a b) =
      ∑ d : ImmSourceIndex n side a b, ∑ p : Fin (immPaths n hn).length,
        ((immPathAmplitude n hn (fun x => side x.1) d.1 p) ^ 2 : ℝ) := by
  classical
  rw [immNormalizedMatrix_conjTranspose n hn side a b,
    immNormalizedMatrix_eq_pathShiftMatrix n hn side a b,
    pathShiftMatrix_first_trace]
  · simp
  · intro d p q hpq hs
    rcases immTargetShift_collision_zero n hn side a b d p q hpq hs with hp | hq
    · simp [hp]
    · simp [hq]

end Problem335

end

end OAI
