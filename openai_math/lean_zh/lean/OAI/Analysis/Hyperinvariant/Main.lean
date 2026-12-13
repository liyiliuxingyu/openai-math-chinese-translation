import OAI.Analysis.Hyperinvariant.Witness
import OAI.Analysis.Hyperinvariant.HilbertClassification
import OAI.Analysis.Hyperinvariant.Transport
import OAI.Analysis.Hyperinvariant.CommutantTopology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace Hyperinvariant
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- 每个无穷维可分复 Hilbert 空间上都存在一个非零的范数拟幂零算子，
其交换子代数是强算子拓扑下闭的传递真子代数。 -/
theorem main_theorem (hInf : ¬FiniteDimensional ℂ H) : FullClaim (H := H) := by
  let : Nontrivial H := not_subsingleton_iff_nontrivial.mp (by
    intro hs
    let : Subsingleton H := hs
    exact hInf inferInstance)
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv
    (H := FiniteFactor.SourceHilbert FiniteFactor.SourceCoordinate)
    (K := H) source_infiniteDimensional hInf
  exact fullClaim_of_mainClaim (mainClaim_transport e source_mainClaim)

end Hyperinvariant

end OAI
