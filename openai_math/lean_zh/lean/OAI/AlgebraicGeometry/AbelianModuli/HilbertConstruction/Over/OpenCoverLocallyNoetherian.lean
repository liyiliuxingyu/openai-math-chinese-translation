import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyOpenCover
import Mathlib.AlgebraicGeometry.Noetherian
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 开覆盖成员的局部诺特性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.OpenCoverLocallyNoetherian

/-! 原基底上的开覆盖成员本身的局部诺特性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

theorem overOpenCoverObject_locallyNoetherian
    {B : Scheme.{u}} (G : Over B) [hG : IsLocallyNoetherian G.left]
    (C : Scheme.OpenCover.{v} G.left) (i : C.I₀) :
    IsLocallyNoetherian (Embedded.FamilyOpenCover.overOpenCoverObject G C i).left :=
  @isLocallyNoetherian_of_isOpenImmersion (C.X i) G.left (C.f i) (C.map_prop i) hG

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.OpenCoverLocallyNoetherian
