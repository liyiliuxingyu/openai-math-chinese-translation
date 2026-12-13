import OAI.Combinatorics.EditDistance.AlphabetLower
import OAI.Combinatorics.EditDistance.AlphabetSupremum
import OAI.Combinatorics.EditDistance.WholeMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 编辑距离失真的双边指数界
-/

universe u

theorem edit_distance_main : EditDistortion.MainClaim.{u} := by
  obtain ⟨c,hc,dL,hL⟩ := EditLower.all_lower_clauses.{u}
  obtain ⟨dU,hU⟩ := Filter.eventually_atTop.mp EditUpper.eventual_upper.{u}
  refine ⟨c,32,hc,by norm_num,max dL dU,?_⟩
  intro d hd
  obtain ⟨hl,hw,hs⟩ := hL d ((le_max_left _ _).trans hd)
  obtain ⟨hu,hsu⟩ := hU d ((le_max_right _ _).trans hd)
  exact ⟨fun A inst hA => ⟨hl A hA,hu A hA⟩,hw,hs,hsu⟩

end OAI
