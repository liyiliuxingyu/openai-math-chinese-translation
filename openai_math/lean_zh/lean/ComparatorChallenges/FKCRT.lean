import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
有限 Fortuin–Kasteleyn 地图与布朗连续统随机树。

下文所有组合地图都指定有向半边 0，并对固定该半边、
保持定向的有向半边重标号取商。Euler 示性数为 2 的旋转系统
恰好编码有向球面上的连通地图。
不要求图是简单图。顶点和边分别是旋转置换与
反向置换的轨道。概率律计入边集的每个子集。
这里的指标 n 对应原文的规模 n+1，因而取极限时遍历
所有正整数边数，并非只沿某个子列取极限。

MetricMeasureData 将实际的距离、可测空间和测度封装在一起，
不把保测等距同构类中任意选定的代表
用作全局类型类。有效对象为紧度量概率空间。
GHP 扩展距离取对所有公共等距嵌入的下确界，
这些嵌入由不交并上的伪度量表示。跨空间距离为零只意味着
相应点在公共环境空间中被等同。检验函数有界，
且在有效对象上关于该距离连续。因此，GHP 收敛采用
有界连续检验函数给出的定义（分布弱收敛）。

标准归一化布朗游程采用其标准的三维 Bessel 桥实现，
即将三条相互独立、时长均为 1 的标准布朗桥组成向量，
取该向量的范数。游程不另作尺度变换。
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

namespace FKCRT

abbrev Dart (n : ℕ) := Fin (2 * (n + 1))

abbrev Orbit {n : ℕ} (s : Equiv.Perm (Dart n)) :=
  Quotient (Equiv.Perm.SameCycle.setoid s)

def orbit {n : ℕ} (s : Equiv.Perm (Dart n)) (d : Dart n) : Orbit s :=
  Quotient.mk _ d

instance {n : ℕ} (s : Equiv.Perm (Dart n)) : Fintype (Orbit s) := Fintype.ofFinite _

/-- 边集恰为 A 的生成子图。仅在定义邻接关系时略去自环，
自环作为边轨道仍然存在，具有 FK 权重，并向度数测度贡献
两条有向半边。略去自环不改变距离或 k。 -/
def spanningGraph {n : ℕ} (a s : Equiv.Perm (Dart n)) (A : Set (Orbit a)) :
    SimpleGraph (Orbit s) :=
  SimpleGraph.fromRel fun v w =>
    ∃ d : Dart n, orbit a d ∈ A ∧ orbit s d = v ∧ orbit s (a d) = w

/-- 带标号、连通、可定向且亏格为零的旋转系统。 -/
def MapConditions {n : ℕ} (P : Equiv.Perm (Dart n) × Equiv.Perm (Dart n)) : Prop :=
  Function.Involutive P.1 ∧ (∀ d, P.1 d ≠ d) ∧
  (spanningGraph P.1 P.2 Set.univ).Connected ∧
  Nat.card (Orbit P.2) + Nat.card (Orbit (P.2 * P.1)) = n + 3

abbrev LabelledMap (n : ℕ) :=
  {P : Equiv.Perm (Dart n) × Equiv.Perm (Dart n) // MapConditions P}

/-- 有向地图的保根同构（与两个有向半边置换均相容）。 -/
def MapIso {n : ℕ} (M N : LabelledMap n) : Prop :=
  ∃ r : Equiv.Perm (Dart n), r 0 = 0 ∧
    (∀ d, N.val.1 (r d) = r (M.val.1 d)) ∧
    (∀ d, N.val.2 (r d) = r (M.val.2 d))

abbrev RootedMap (n : ℕ) := Quotient (Relation.EqvGen.setoid (@MapIso n))

instance (n : ℕ) : Fintype (RootedMap n) := Fintype.ofFinite _

def reversal {n : ℕ} (M : RootedMap n) : Equiv.Perm (Dart n) := M.out.val.1

def rotation {n : ℕ} (M : RootedMap n) : Equiv.Perm (Dart n) := M.out.val.2

abbrev Vertex {n : ℕ} (M : RootedMap n) := Orbit (rotation M)
abbrev Edge {n : ℕ} (M : RootedMap n) := Orbit (reversal M)

def graph {n : ℕ} (M : RootedMap n) (A : Set (Edge M)) : SimpleGraph (Vertex M) :=
  spanningGraph (reversal M) (rotation M) A

/-- 原文中的 k_M(A)，计入孤立顶点。 -/
def clusterCount {n : ℕ} (M : RootedMap n) (A : Finset (Edge M)) : ℕ :=
  Nat.card (graph M (A : Set (Edge M))).ConnectedComponent

/-- 式 eq:finite-law 中带装饰有限地图的精确权重。 -/
def fkWeight {n : ℕ} (q : ℝ) (M : RootedMap n) (A : Finset (Edge M)) : ℝ :=
  Real.rpow q ((clusterCount M A : ℝ) +
    ((A.card : ℝ) - (Nat.card (Vertex M) : ℝ)) / 2)

def partition (q : ℝ) (n : ℕ) : ℝ :=
  ∑ M : RootedMap n, ∑ A : Finset (Edge M), fkWeight q M A

/-- 带测度的度量空间的分项表示。有效性条件见下文。 -/
structure MetricMeasureData where
  Carrier : Type
  distance : Carrier → Carrier → ℝ
  measurableSpace : MeasurableSpace Carrier
  mass : @Measure Carrier measurableSpace

/-- 恰为配备各自 Borel σ 代数的紧度量概率空间。 -/
def MetricMeasureData.Valid (X : MetricMeasureData) : Prop :=
  ∃ m : MetricSpace X.Carrier,
    letI := m
    (∀ x y, dist x y = X.distance x y) ∧
    CompactSpace X.Carrier ∧ X.measurableSpace = borel X.Carrier ∧
    X.mass Set.univ = 1

/-- 归一化度数测度由有向半边上的均匀测度推前到顶点集而得。 -/
def degreeMass {n : ℕ} (M : RootedMap n) :
    @Measure (Vertex M) ⊤ :=
  letI : MeasurableSpace (Vertex M) := ⊤
  ∑ d : Dart n, ENNReal.ofReal (1 / (2 * (n + 1) : ℝ)) •
    Measure.dirac (orbit (rotation M) d)

/-- 度量概率空间不包含根和装饰。 -/
def mapSpace {n : ℕ} (scale : ℝ) (M : RootedMap n) : MetricMeasureData where
  Carrier := Vertex M
  distance v w := scale * ((graph M Set.univ).dist v w : ℝ)
  measurableSpace := ⊤
  mass := degreeMass M

/-- 不交并上使各嵌入等距的环境伪度量。 -/
def Amalgamates (X Y : MetricMeasureData)
    (m : PseudoMetricSpace (X.Carrier ⊕ Y.Carrier)) : Prop :=
  letI := m
  (∀ x x', dist (Sum.inl x : X.Carrier ⊕ Y.Carrier) (Sum.inl x') = X.distance x x') ∧
  (∀ y y', dist (Sum.inr y : X.Carrier ⊕ Y.Carrier) (Sum.inr y') = Y.distance y y')

def ambientCost (X Y : MetricMeasureData)
    (m : PseudoMetricSpace (X.Carrier ⊕ Y.Carrier)) : ℝ≥0∞ :=
  letI := m
  letI : MeasurableSpace (X.Carrier ⊕ Y.Carrier) := borel _
  max (Metric.hausdorffEDist (Set.range (Sum.inl : X.Carrier → X.Carrier ⊕ Y.Carrier))
    (Set.range (Sum.inr : Y.Carrier → X.Carrier ⊕ Y.Carrier)))
    (levyProkhorovEDist
      (@Measure.map X.Carrier (X.Carrier ⊕ Y.Carrier) X.measurableSpace
        (borel _) Sum.inl X.mass)
      (@Measure.map Y.Carrier (X.Carrier ⊕ Y.Carrier) Y.measurableSpace
        (borel _) Sum.inr Y.mass))

/-- 原文中用嵌入同一空间的等距映射定义的 GHP 距离。 -/
def ghpEDist (X Y : MetricMeasureData) : ℝ≥0∞ :=
  ⨅ m : {m : PseudoMetricSpace (X.Carrier ⊕ Y.Carrier) // Amalgamates X Y m},
    ambientCost X Y m.val

/-- 在给定的表示上写出紧度量概率空间按保测等距同构取商后
所得空间上的有界连续检验函数。 -/
def IsGHPTest (F : MetricMeasureData → ℝ) : Prop :=
  (∃ C : ℝ, ∀ X, |F X| ≤ C) ∧
  ∀ X, X.Valid → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ Y, Y.Valid → ghpEDist X Y < ENNReal.ofReal δ → |F Y - F X| < ε

/-- 原文中的游程伪度量，取闭区间上的最小值。 -/
def excursionDist (e : unitInterval → ℝ) (s t : unitInterval) : ℝ :=
  e s + e t - 2 * sInf (e '' Set.uIcc s t)

abbrev ExcursionTree (e : unitInterval → ℝ) :=
  Quotient (Relation.EqvGen.setoid (fun s t => excursionDist e s t = 0))

def treeProjection (e : unitInterval → ℝ) (t : unitInterval) : ExcursionTree e :=
  Quotient.mk _ t

/-- 按 d_e=0 取商所得的空间、诱导度量以及均匀时间测度的推前。
当 e 连续时，无须再取等价闭包。诱导距离
与代表元的选取无关，这正是伪度量论证所要求的性质。 -/
def treeSpace (e : unitInterval → ℝ) : MetricMeasureData :=
  letI : TopologicalSpace (ExcursionTree e) :=
    TopologicalSpace.coinduced (treeProjection e) inferInstance
  letI : MeasurableSpace (ExcursionTree e) := borel _
  { Carrier := ExcursionTree e
    distance := fun x y => excursionDist e x.out y.out
    measurableSpace := borel _
    mass := Measure.map (treeProjection e) (volume : Measure unitInterval) }

/-- 用 3 维 Bessel 桥实现的标准归一化游程。 -/
def standardExcursion {Ω : Type} (B : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : unitInterval) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (B i ⟨(t : ℝ), t.property.1⟩ ω -
    (t : ℝ) * B i 1 ω) ^ 2)

/-- 边数为 n+1 时在有限概率律下的精确期望。 -/
def finiteExpectation (q scale : ℝ) (n : ℕ) (F : MetricMeasureData → ℝ) : ℝ :=
  ∑ M : RootedMap n, ∑ A : Finset (Edge M),
    (fkWeight q M A / partition q n) * F (mapSpace scale M)

def brownianExpectation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Fin 3 → ℝ≥0 → Ω → ℝ) (F : MetricMeasureData → ℝ) : ℝ :=
  ∫ ω, F (treeSpace (standardExcursion B ω)) ∂P

/-- thm:main。对布朗运动各个实现所用的量词表明，极限是
标准游程树的分布，不依赖于特定耦合的选取。 -/
def MainStatement : Prop :=
  ∀ q : ℝ, 4 < q → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ P →
      ∀ B : Fin 3 → ℝ≥0 → Ω → ℝ,
        (∀ i, @IsBrownianReal Ω mΩ (B i) P) →
        @iIndepFun Ω (Fin 3) mΩ (fun _ => ℝ≥0 → ℝ) (fun _ => inferInstance)
          (fun i ω t => B i t ω) P →
        ∀ F : MetricMeasureData → ℝ, IsGHPTest F →
          Tendsto (fun n : ℕ => finiteExpectation q (c / Real.sqrt (n + 1)) n F)
            atTop (𝓝 (@brownianExpectation Ω mΩ P B F))


/-- 有限 FK 地图在 GHP 距离下依分布收敛到标准布朗连续统随机树（CRT）。 -/
theorem finite_fk_maps_converge_to_brownian_crt : MainStatement := by
  sorry

end FKCRT
end

end OAI
