import OAI.Geometry.SurfaceImmersion.Geometry.ConditionalMain
import OAI.Geometry.SurfaceImmersion.Whitney.WhitneySurfaceImmersion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 每个紧致光滑黎曼曲面，包括不可定向或
不连通的曲面，都能光滑等距地浸入四维
欧氏空间。 -/
noncomputable section
open Manifold
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]

theorem smooth_isometric_immersion (g : SmoothMetric M) :
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F :=
  smooth_isometric_immersion_conditional g PublishedInputs.whitneySurfaceInput

end ClosedSurfaceR4.FiniteOrderSmoothing

end

end OAI
