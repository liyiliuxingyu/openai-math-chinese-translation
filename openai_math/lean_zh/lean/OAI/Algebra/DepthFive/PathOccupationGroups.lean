import OAI.Algebra.DepthFive.FockPaths
import OAI.Algebra.DepthFive.ImmOperatorPaths
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators
namespace Problem335

variable {σ : Type*} [DecidableEq σ]

/-- 一条路径上属于给定布尔变量组的坐标，
视为该组自身坐标类型的元素。 -/
def selectedPathCoordinates (side : σ → Bool) (p : List σ) (b : Bool) :
    Finset {x // side x = b} :=
  p.toFinset.subtype (fun x => side x = b)

@[simp] theorem mem_selectedPathCoordinates (side : σ → Bool) (p : List σ)
    (b : Bool) (x : {x // side x = b}) :
    x ∈ selectedPathCoordinates side p b ↔ x.val ∈ p := by
  simp [selectedPathCoordinates]

theorem card_selectedPathCoordinates (side : σ → Bool) (p : List σ)
    (hp : p.Nodup) (b : Bool) :
    (selectedPathCoordinates side p b).card =
      (p.filter (fun x => side x == b)).length := by
  rw [selectedPathCoordinates, Finset.card_subtype]
  have hf : p.toFinset.filter (fun x => side x = b) =
      (p.filter (fun x => side x == b)).toFinset := by
    ext x
    simp
  rw [hf]
  exact List.toFinset_card_of_nodup (hp.filter _)

/-- 将无平方因子的路径乘积按两个坐标组拆分。 -/
theorem path_product_split {R : Type*} [CommMonoid R]
    (side : σ → Bool) (p : List σ) (hp : p.Nodup) (f g : σ → R) :
    (p.map (fun x => if side x then f x else g x)).prod =
      (∏ x ∈ selectedPathCoordinates side p true, f x.val) *
        ∏ x ∈ selectedPathCoordinates side p false, g x.val := by
  rw [← List.prod_toFinset _ hp]
  simp only [selectedPathCoordinates, Finset.prod_subtype_eq_prod_filter]
  rw [← Finset.prod_filter_mul_prod_filter_not p.toFinset
    (fun x => side x = true) (fun x => if side x then f x else g x)]
  congr 1
  · apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  · have hf : p.toFinset.filter (fun x => ¬side x = true) =
        p.toFinset.filter (fun x => side x = false) := by
      ext x
      simp
    rw [hf]
    apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]

/-- Fock 振幅的平方恰等于微分占据数与乘法占据数的后继值
的乘积，两组坐标的类型互不相交。 -/
theorem pathAmplitude_sq_split [Fintype σ] (side : σ → Bool)
    (p : List σ) (hp : p.Nodup) (d : σ →₀ ℕ) :
    ((p.map (occupationAmplitude side d)).prod) ^ 2 =
      (∏ x ∈ selectedPathCoordinates side p true, (d x.val : ℝ)) *
        ∏ x ∈ selectedPathCoordinates side p false, ((d x.val : ℝ) + 1) := by
  rw [pathAmplitude_sq]
  exact path_product_split side p hp _ _

/-- 从路径中选取坐标所得的数量恰好等于
选取其层标号所得的数量。 -/
theorem card_selectedPathCoordinates_of_labels {ι : Type*} [DecidableEq ι]
    (side : σ → Bool) (labels : List σ) (p : List (σ × ι × ι))
    (hlabels : p.map Prod.fst = labels) (hnodup : labels.Nodup) (b : Bool) :
    (selectedPathCoordinates (fun x : σ × ι × ι => side x.1) p b).card =
      (labels.filter (fun x => side x == b)).length := by
  have hp : p.Nodup := List.Nodup.of_map Prod.fst (hlabels ▸ hnodup)
  rw [card_selectedPathCoordinates _ _ hp]
  rw [← hlabels, List.filter_map, List.length_map]
  rfl

/-- 每条实际 IMM 路径在每个选中层都恰好选取一个坐标，
即使该层包含未起作用的端点坐标也如此。 -/
theorem immPath_selectedCoordinates_card (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (p : List (Fin n × Fin n × Fin n))
    (hp : p ∈ immPaths n hn) (b : Bool) :
    (selectedPathCoordinates (fun x : Fin n × Fin n × Fin n => side x.1) p b).card =
      (Finset.univ.filter (fun t : Fin n => side t = b)).card := by
  rw [card_selectedPathCoordinates_of_labels side (List.finRange n) p
    (immPaths_labels n hn p hp) (List.nodup_finRange n)]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter
    (fun x => side x == b))]
  congr 1
  ext x
  simp

/-- 两个独立占据数组中第一个迹的具体 IMM 路径权重。 -/
theorem immPathAmplitude_sq_split (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (p : List (Fin n × Fin n × Fin n))
    (hp : p ∈ immPaths n hn) (d : (Fin n × Fin n × Fin n) →₀ ℕ) :
    ((p.map (occupationAmplitude (fun x => side x.1) d)).prod) ^ 2 =
      (∏ x ∈ selectedPathCoordinates (fun x : Fin n × Fin n × Fin n => side x.1)
        p true, (d x.val : ℝ)) *
      ∏ x ∈ selectedPathCoordinates (fun x : Fin n × Fin n × Fin n => side x.1)
        p false, ((d x.val : ℝ) + 1) :=
  pathAmplitude_sq_split _ p (immPaths_nodup n hn p hp) d

/-- 与 `bidegreeExponentsEquiv` 相对应的补集纤维形式。 -/
def complementaryPathCoordinates (side : σ → Bool) (p : List σ) :
    Finset {x // ¬side x = true} :=
  p.toFinset.subtype (fun x => ¬side x = true)

@[simp] theorem mem_complementaryPathCoordinates (side : σ → Bool) (p : List σ)
    (x : {x // ¬side x = true}) :
    x ∈ complementaryPathCoordinates side p ↔ x.val ∈ p := by
  simp [complementaryPathCoordinates]

theorem path_product_split_complement {R : Type*} [CommMonoid R]
    (side : σ → Bool) (p : List σ) (hp : p.Nodup) (f g : σ → R) :
    (p.map (fun x => if side x then f x else g x)).prod =
      (∏ x ∈ selectedPathCoordinates side p true, f x.val) *
        ∏ x ∈ complementaryPathCoordinates side p, g x.val := by
  rw [← List.prod_toFinset _ hp]
  simp only [selectedPathCoordinates, complementaryPathCoordinates,
    Finset.prod_subtype_eq_prod_filter]
  rw [← Finset.prod_filter_mul_prod_filter_not p.toFinset
    (fun x => side x = true) (fun x => if side x then f x else g x)]
  congr 1
  · apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  · apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]

theorem pathAmplitude_sq_split_complement [Fintype σ] (side : σ → Bool)
    (p : List σ) (hp : p.Nodup) (d : σ →₀ ℕ) :
    ((p.map (occupationAmplitude side d)).prod) ^ 2 =
      (∏ x ∈ selectedPathCoordinates side p true, (d x.val : ℝ)) *
        ∏ x ∈ complementaryPathCoordinates side p, ((d x.val : ℝ) + 1) := by
  rw [pathAmplitude_sq]
  exact path_product_split_complement side p hp _ _

theorem immPath_complementaryCoordinates_card (n : ℕ) (hn : 0 < n)
    (side : Fin n → Bool) (p : List (Fin n × Fin n × Fin n))
    (hp : p ∈ immPaths n hn) :
    (complementaryPathCoordinates (fun x : Fin n × Fin n × Fin n => side x.1) p).card =
      (Finset.univ.filter (fun t : Fin n => ¬side t = true)).card := by
  simpa only [complementaryPathCoordinates, selectedPathCoordinates, Finset.card_subtype,
    Bool.not_eq_true]
    using immPath_selectedCoordinates_card n hn side p hp false

end Problem335

end

end OAI
