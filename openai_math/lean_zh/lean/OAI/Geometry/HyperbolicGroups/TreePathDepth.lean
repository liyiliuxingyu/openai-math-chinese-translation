import Mathlib
import OAI.Geometry.HyperbolicGroups.TreePathHull
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem tree_path_band_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r a : V) (L H : ℕ) :
    ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H)).card ≤ H+1-L := by
  classical
  let p := rootedTreePath G hG r a
  have hp : p.IsPath := rootedTreePath_isPath G hG r a
  have hsub : (p.support.toFinset.filter (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H)) ⊆
      (Finset.Icc L H).image p.getVert := by
    intro v hv
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
    have hvp := List.mem_toFinset.mp hv
    have he := p.getVert_length_takeUntil hvp
    rw [tree_path_length_eq_dist hG _ (hp.takeUntil hvp)] at he
    exact Finset.mem_image.mpr ⟨G.dist r v,Finset.mem_Icc.mpr hd,he⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (Nat.card_Icc L H)

omit [Fintype V] in
/-- 每条从根出发的路径在每个深度至多含一个顶点。因此，k 条根路径
落在选定广度优先搜索带中的顶点数至多为带宽的 k 倍，
与路径总长无关。这样就无需以任何收缩操作代替原路径。 -/
theorem treePathHull_band_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (A : Finset V) (L H : ℕ) :
    ((treePathHull G hG r A).filter
      (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H)).card ≤ A.card*(H+1-L) := by
  classical
  have he : (treePathHull G hG r A).filter
      (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H) =
      A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset.filter
        (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H)) := by
    ext v
    simp only [Finset.mem_filter,mem_treePathHull,Finset.mem_biUnion,List.mem_toFinset]
    aesop
  rw [he]
  calc
    _ ≤ ∑ a ∈ A, ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ G.dist r v ∧ G.dist r v ≤ H)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (H+1-L) := Finset.sum_le_sum (fun a _ => tree_path_band_card_le G hG r a L H)
    _ = A.card*(H+1-L) := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
