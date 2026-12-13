import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

open Set MeasureTheory ProbabilityTheory

namespace CriticalPercolation

/-- 带有标号键的无向图，允许自环和平行键。 -/
structure BondGraph (V E : Type*) where
  ends : E → Sym2 V

namespace BondGraph
variable {V E : Type*} (G : BondGraph V E)

/-- 由保留的键构成的图。`fromEdgeSet` 会去掉自环。 -/
def openGraph (ω : Set E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.ends '' ω)

/-- 保留所有键时的底层连通性图。 -/
def fullGraph : SimpleGraph V := G.openGraph Set.univ

/-- 局部有限性按键的条数判定，重键对应的同一邻点须重复计数。 -/
def LocallyFinite : Prop := ∀ v : V, {e : E | v ∈ G.ends e}.Finite

/-- 自同构保持顶点和键的结构，包括键的重数。 -/
structure Aut where
  vertex : V ≃ V
  edge : E ≃ E
  preserves : ∀ e, G.ends (edge e) = Sym2.map vertex (G.ends e)

/-- 在全体自同构组成的群的作用下，顶点轨道只有有限多个。 -/
def QuasiTransitive : Prop :=
  ∃ S : Set V, S.Finite ∧ ∀ v : V, ∃ s ∈ S, ∃ φ : G.Aut, φ.vertex s = v

/-- 用有限的开路径定义开簇，其中包括长度为零的路径。 -/
def cluster (ω : Set E) (v : V) : Set V := {w | (G.openGraph ω).Reachable v w}

/-- 至少有一个开簇为无穷簇的事件。 -/
def percolates : Set (Set E) := {ω | ∃ v : V, (G.cluster ω v).Infinite}

/-- 各条带标号的键以概率 `p ∈ [0,1]` 相互独立地保留。 -/
noncomputable def law (_G : BondGraph V E) (p : unitInterval) : Measure (Set E) :=
  ProbabilityTheory.setBernoulli Set.univ p

/-- 使出现无穷簇的概率为正的参数的下确界。 -/
noncomputable def criticalProbability : unitInterval :=
  sInf {p : unitInterval | 0 < G.law p G.percolates}

/-- 当临界概率小于一时，临界 Bernoulli 键渗流中
不存在无穷簇。 -/
theorem no_percolation_at_criticality [Infinite V]
    (hconnected : G.fullGraph.Connected)
    (hlocal : G.LocallyFinite)
    (hquasi : G.QuasiTransitive)
    (hpc : G.criticalProbability < 1) :
    G.law G.criticalProbability G.percolates = 0 := by
  sorry

end BondGraph
end CriticalPercolation

end OAI
