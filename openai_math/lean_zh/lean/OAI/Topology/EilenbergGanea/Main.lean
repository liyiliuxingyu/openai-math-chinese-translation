import OAI.Topology.EilenbergGanea.Dimension
import OAI.Topology.EilenbergGanea.CubicalCover
import OAI.AlgebraicTopology.CWComplex.Presentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open Classical Set Metric Topology

namespace EilenbergGanea
universe u

/-- 排除的是任意通常意义下的 2 维分类 CW 空间，
范围不限于有限表现或仅有有限多个轨道的胞腔复形。 -/
theorem source_no_classifyingSpace_two : ¬ HasClassifyingSpace.{u} SourceGroup 2 := by
  rintro ⟨X,tX,hTX,cX,hd,hpc,x,⟨χ⟩,E,tE,hcon,p,cov,hs⟩
  let : TopologicalSpace X := tX
  let : T2Space X := hTX
  let : Topology.CWComplex (Set.univ : Set X) := cX
  let : PathConnectedSpace X := hpc
  let : TopologicalSpace E := tE
  let : ContractibleSpace E := hcon
  obtain ⟨A,a,ha,r,hr,hp,B,hB⟩ := CWPresentation.ordinary_boundary_basis cov hd hs x χ
  exact source_no_boundary_basis a ha r hr hp B hB

/-- 原文定理 1.1，针对指定的含 103 个胞腔的旗三角剖分及其实际的
Artin 高度同态的核。最后一个合取项对假设存在的普通 CW 模型
所在的宇宙具有多态性，并且对胞腔数目没有限制。 -/
theorem source_main :
    Group.FG SourceGroup ∧ Group.ResiduallyFinite SourceGroup ∧
    cohomologicalDimension SourceGroup = 2 ∧
    HasClassifyingSpace.{0} SourceGroup 3 ∧
    ¬ HasClassifyingSpace.{u} SourceGroup 2 :=
  ⟨source_finitely_generated,source_residuallyFinite,source_cohomologicalDimension,
    source_hasClassifyingSpace_three,source_no_classifyingSpace_two⟩

end EilenbergGanea


end

end OAI
