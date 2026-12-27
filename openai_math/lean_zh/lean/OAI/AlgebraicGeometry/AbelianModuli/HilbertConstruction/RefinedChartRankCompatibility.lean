import Mathlib.CategoryTheory.Category.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 加细坐标图上秩的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RefinedChartRankCompatibility

/-! 加细坐标图上的秩映射可由原来的三个
交换三角形推出。 -/

open _root_.CategoryTheory
universe v u

theorem compositeRankMap_from_chart
    {C : Type u} [Category.{v} C] {V M F J G B K : C}
    (a : V ⟶ M) (u : M ⟶ G) (c : V ⟶ G) (p : G ⟶ B)
    (q : M ⟶ F) (h : F ⟶ J) (t : J ⟶ B) (r : B ⟶ K) (s : J ⟶ K)
    (hb : a ≫ u = c) (hu : u ≫ p = (q ≫ h) ≫ t) (hs : t ≫ r = s) :
    ((a ≫ q) ≫ h) ≫ s = (c ≫ p) ≫ r := by
  calc
    ((a ≫ q) ≫ h) ≫ s = ((a ≫ (q ≫ h)) ≫ t) ≫ r := by
      simp only [Category.assoc, hs]
    _ = (a ≫ ((q ≫ h) ≫ t)) ≫ r := by rw [Category.assoc a (q ≫ h) t]
    _ = (a ≫ (u ≫ p)) ≫ r := congrArg (fun k => (a ≫ k) ≫ r) hu.symm
    _ = ((a ≫ u) ≫ p) ≫ r := by rw [← Category.assoc a u p]
    _ = (c ≫ p) ≫ r := by rw [hb]

/-- 保留坐标图上已命名的复合，直至用一般方法消去定义它的等式。 -/
theorem compositeRankMap_from_namedChart
    {C : Type u} [Category.{v} C] {V M F J G B K : C}
    (a : V ⟶ M) (u : M ⟶ G) (c : V ⟶ G) (p : G ⟶ B)
    (q : M ⟶ F) (h : F ⟶ J) (t : J ⟶ B) (r : B ⟶ K) (s : J ⟶ K)
    (qh : M ⟶ J) (hqh : qh = q ≫ h)
    (hb : a ≫ u = c) (hu : u ≫ p = qh ≫ t) (hs : t ≫ r = s) :
    ((a ≫ q) ≫ h) ≫ s = (c ≫ p) ≫ r := by
  subst qh
  exact compositeRankMap_from_chart a u c p q h t r s hb hu hs

/-- 相容的覆盖映射在加细上给出相同的秩映射。 -/
theorem compositeRankMap_from_coverTransition
    {C : Type u} [Category.{v} C] {V W M F J G B K : C}
    (e : V ⟶ W) (a : W ⟶ M) (q : M ⟶ F) (h : F ⟶ J) (s : J ⟶ K)
    (cv : V ⟶ G) (cw : W ⟶ G) (p : G ⟶ B) (r : B ⟶ K) (v : V ⟶ K)
    (hv : v = (cv ≫ p) ≫ r) (hw : ((a ≫ q) ≫ h) ≫ s = (cw ≫ p) ≫ r)
    (hc : e ≫ cw = cv) : v = (((e ≫ a) ≫ q) ≫ h) ≫ s := by
  calc
    v = (cv ≫ p) ≫ r := hv
    _ = ((e ≫ cw) ≫ p) ≫ r := congrArg (fun b => (b ≫ p) ≫ r) hc.symm
    _ = e ≫ (((a ≫ q) ≫ h) ≫ s) := by
      rw [hw]
      simp only [Category.assoc]
    _ = (((e ≫ a) ≫ q) ≫ h) ≫ s := by simp only [Category.assoc]

/-- 沿覆盖的过渡映射转移一个坐标图上的秩等式。原来的
箭头由两个等式推断出来。 -/
theorem compositeRankMap_after_coverTransition
    {C : Type u} [Category.{v} C] {V W M F J G B K : C}
    {e : V ⟶ W} {a : W ⟶ M} {q : M ⟶ F} {h : F ⟶ J} {s : J ⟶ K}
    {cv : V ⟶ G} {cw : W ⟶ G} {p : G ⟶ B} {r : B ⟶ K}
    (hw : ((a ≫ q) ≫ h) ≫ s = (cw ≫ p) ≫ r)
    (hc : e ≫ cw = cv) : (((e ≫ a) ≫ q) ≫ h) ≫ s = (cv ≫ p) ≫ r :=
  (compositeRankMap_from_coverTransition e a q h s cv cw p r
    ((cv ≫ p) ≫ r) rfl hw hc).symm

/-- 利用两个秩映射原有的公共目标来比较它们。 -/
theorem rankMaps_eq_of_same_target {α : Sort u} {a b c : α}
    (ha : a = c) (hb : b = c) : a = b :=
  ha.trans hb.symm

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RefinedChartRankCompatibility
