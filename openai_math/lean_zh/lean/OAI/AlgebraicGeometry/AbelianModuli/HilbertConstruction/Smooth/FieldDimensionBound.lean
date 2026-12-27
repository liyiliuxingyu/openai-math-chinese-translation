import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SchemeChainStalkDimension
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.RationalStalkDimension
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 域上概形的维数界 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldDimensionBound

noncomputable section

/-! 若代数闭域上的光滑概形具有给定的相对维数，
则这一维数也是整体维数的上界。每条不可约闭子集链
的最小成员都包含一个闭有理点，
链长以该点处实际茎的维数为界。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace _root_.Order
universe u

theorem smoothField_topologicalKrullDim_le
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (g : ℕ) [SmoothOfRelativeDimension g p] :
    topologicalKrullDim X ≤ (g : ℕ) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth g p
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  change Order.krullDim (IrreducibleCloseds X) ≤ (g : ℕ)
  unfold Order.krullDim
  apply iSup_le
  intro C
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints C.head.isIrreducible.nonempty
    C.head.isClosed.isLocallyClosed
  let s := pointOfClosedPoint p x hclosed
  have hs : s ≫ p = 𝟙 _ := pointOfClosedPoint_comp p x hclosed
  have hlocal : ringKrullDim (X.presheaf.stalk x) ≤ (g : ℕ) := by
    have hpt : s (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply p x hclosed _
    exact (congrArg (fun z : X => ringKrullDim (X.presheaf.stalk z) ≤ (g : ℕ)) hpt).mp
      (RationalStalkDimension.smoothRationalPoint_stalk_krullDim_le p g s hs)
  exact (SchemeChainStalkDimension.scheme_irreducibleChain_length_le_stalkDimension X C x hx).trans hlocal

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldDimensionBound
