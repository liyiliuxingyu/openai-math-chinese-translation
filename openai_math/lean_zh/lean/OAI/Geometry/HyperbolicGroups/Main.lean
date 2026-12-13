import Mathlib
import OAI.Geometry.HyperbolicGroups.CompactLocalCATGeometric
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

section


/-! 所有存在性子句均使用
同一个选定的有限复形及其实际的基本群。 -/
noncomputable section
namespace HyperbolicObstruction
universe u

theorem main : MainStatement.{u} := by
  obtain ⟨K,x,C,hconn,hasph,_,hC,hfill,hno,hhyp⟩ :=
    IncidenceTemplate.exists_finite_aspherical_hyperbolic_noAction.{u}
  refine ⟨K,x,C,hconn,hasph,hC,hfill,hno,hhyp,?_⟩
  intro L he
  exact homotopy_incompatibleLocalCATNegOne x hno he.some

end HyperbolicObstruction
end
end










end OAI
