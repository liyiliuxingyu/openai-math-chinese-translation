import OAI.Combinatorics.ContingencyTables.Sampling.AllSamplingMachine
import OAI.Combinatorics.ContingencyTables.Sampling.ExactSamplingMachine
import OAI.Combinatorics.ContingencyTables.Counting.CountingMainMachine
import OAI.Combinatorics.ContingencyTables.Dense.FiniteBoxPrekopa
import OAI.Combinatorics.ContingencyTables.Dense.FiniteCheegerProof
import OAI.Combinatorics.ContingencyTables.Transport.EdmondsKarpBound
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 任意给定边际和的列联表的采样与计数

利用有限盒上的 Prékopa–Leindler 不等式、有限情形的 Cheeger 不等式
和 Edmonds–Karp 界，可以得到采样与计数算法，
其比特运算成本均有一致的多项式上界。
-/
namespace ContingencyTables

/-- 论文 200-01 给出一个近似均匀采样器，每次运行的成本都有多项式上界。 -/
theorem boundedSampling : Algorithms.BoundedSamplingStatement :=
  SmallGraphProfiles.boundedSampling_conditional
    PublishedInputs.finiteBoxPrekopaLeindler (fun _ _ => CheegerProof.finiteCheeger)

/-- 论文 200-01 给出期望比特运行时间为多项式的精确均匀采样算法。 -/
theorem exactSampling : Algorithms.ExactSamplingStatement :=
  SmallGraphProfiles.exactSampling_conditional
    PublishedInputs.finiteBoxPrekopaLeindler (fun _ _ => CheegerProof.finiteCheeger)

/-- 论文 200-02 给出单元格有界的列联表计数的全多项式时间随机近似方案（FPRAS），采用公开的公平随机比特机。 -/
theorem counting : Algorithms.CountingStatement :=
  CountingExecutedMachine.counting_conditional EdmondsKarpBound.edmondsKarp1972Theorem1
    PublishedInputs.finiteBoxPrekopaLeindler (fun _ _ => CheegerProof.finiteCheeger)

end ContingencyTables

end OAI
