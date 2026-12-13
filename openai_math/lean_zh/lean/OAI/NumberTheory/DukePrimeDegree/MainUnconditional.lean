import OAI.NumberTheory.DukePrimeDegree.MainStarkDischarged
import OAI.NumberTheory.DukePrimeDegree.Entropy.RegularEntropyDischarge
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 素数次数的环面轨道包的等分布

在证明 Stark 零点排除结论以及素数次数下的正熵刚性结论后，
得到手稿中完整的轨道包定理。
格与数域均允许变化，因而涵盖非极大的乘子整环
与任意指定的局部位似类型。由紧性可知，
按体积加权的完整轨道包不会发生质量逃逸。
-/

open MeasureTheory Filter
open scoped Topology
namespace DukePrimeDegree
open PrimeDegreePackets

universe u

/-- 定理 1.1 表明，当乘子整环的判别式趋于无穷时，按体积加权的完整轨道包收敛到 Haar
概率测度。 -/
theorem prime_degree_packet_equidistribution_unconditional
    (d : ℕ) (hprime : Nat.Prime (d+1)) (hfive : 5 ≤ d+1)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NumberField.IsTotallyReal (K i)]
    (M : ∀ i, PrimeDegreePackets.FullLattice (d+1) (K i))
    (σ : ∀ i, OrderedEmbeddings (d+1) (K i))
    (hn : ∀ i, Module.finrank ℚ (K i)=d+1)
    (hD : Tendsto (fun i => PrimeDegreePackets.multiplierDiscriminant (M i)) atTop atTop) :
    ∃ ν : ProbabilityMeasure (X (d+1)),
      IsHaarProbability (ν : Measure (X (d+1))) ∧
      Tendsto (fun i => packetProbability (M i) (σ i) (hn i)
        (hprime.odd_of_ne_two (by omega))) atTop (𝓝 ν) ∧
      IsTightMeasureSet (Set.range (fun i => packetMeasure (M i) (σ i))) := by
  exact prime_degree_packet_equidistribution_of_EKL d hprime hfive
    (eklPrimeInput_unconditional d) K M σ hn hD

/-- 同一族轨道包收敛到任意指定的 Haar 概率测度。 -/
theorem prime_degree_packets_tendsto_haar_unconditional
    (d : ℕ) (hprime : Nat.Prime (d+1)) (hfive : 5 ≤ d+1)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NumberField.IsTotallyReal (K i)]
    (M : ∀ i, PrimeDegreePackets.FullLattice (d+1) (K i))
    (σ : ∀ i, OrderedEmbeddings (d+1) (K i))
    (hn : ∀ i, Module.finrank ℚ (K i)=d+1)
    (hD : Tendsto (fun i => PrimeDegreePackets.multiplierDiscriminant (M i)) atTop atTop)
    (m : ProbabilityMeasure (X (d+1)))
    (hm : IsHaarProbability (m : Measure (X (d+1)))) :
    Tendsto (fun i => packetProbability (M i) (σ i) (hn i)
      (hprime.odd_of_ne_two (by omega))) atTop (𝓝 m) := by
  obtain ⟨ν,hν,hconv,_⟩ :=
    prime_degree_packet_equidistribution_unconditional d hprime hfive K M σ hn hD
  have heq : ν=m := Subtype.ext (isHaarProbability_unique hν hm)
  rwa [heq] at hconv

/-- 定理 1.1 表述为完整轨道包所对应的实际测度的弱收敛，
包括整个测度族的紧性。 -/
theorem prime_degree_packet_measure_equidistribution_unconditional
    (d : ℕ) (hprime : Nat.Prime (d+1)) (hfive : 5 ≤ d+1)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NumberField.IsTotallyReal (K i)]
    (M : ∀ i, PrimeDegreePackets.FullLattice (d+1) (K i))
    (σ : ∀ i, OrderedEmbeddings (d+1) (K i))
    (hn : ∀ i, Module.finrank ℚ (K i)=d+1)
    (hD : Tendsto (fun i => PrimeDegreePackets.multiplierDiscriminant (M i)) atTop atTop) :
    ∃ ν : Measure (X (d+1)), IsHaarProbability ν ∧
      WeakProbabilityConvergence (fun i => packetMeasure (M i) (σ i)) ν ∧
      IsTightMeasureSet (Set.range (fun i => packetMeasure (M i) (σ i))) := by
  obtain ⟨ν, hν, hconv, htight⟩ :=
    prime_degree_packet_equidistribution_unconditional d hprime hfive K M σ hn hD
  refine ⟨(ν : Measure (X (d+1))), hν, ?_, htight⟩
  exact (weakProbabilityConvergence_iff
    (fun i => packetProbability (M i) (σ i) (hn i)
      (hprime.odd_of_ne_two (by omega))) ν).mpr hconv

/-- 以有界连续检验函数表述，完整轨道包的测度
弱收敛到任意指定的 Haar 概率测度。 -/
theorem prime_degree_packet_measures_tendsto_haar_unconditional
    (d : ℕ) (hprime : Nat.Prime (d+1)) (hfive : 5 ≤ d+1)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NumberField.IsTotallyReal (K i)]
    (M : ∀ i, PrimeDegreePackets.FullLattice (d+1) (K i))
    (σ : ∀ i, OrderedEmbeddings (d+1) (K i))
    (hn : ∀ i, Module.finrank ℚ (K i)=d+1)
    (hD : Tendsto (fun i => PrimeDegreePackets.multiplierDiscriminant (M i)) atTop atTop)
    (m : ProbabilityMeasure (X (d+1)))
    (hm : IsHaarProbability (m : Measure (X (d+1)))) :
    WeakProbabilityConvergence (fun i => packetMeasure (M i) (σ i))
      (m : Measure (X (d+1))) := by
  exact (weakProbabilityConvergence_iff
    (fun i => packetProbability (M i) (σ i) (hn i)
      (hprime.odd_of_ne_two (by omega))) m).mpr
    (prime_degree_packets_tendsto_haar_unconditional d hprime hfive K M σ hn hD m hm)

end DukePrimeDegree

end OAI
