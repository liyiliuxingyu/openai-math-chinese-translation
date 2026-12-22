import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.ProjectivePresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PolarizationData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 纤维的射影性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
丰沛丛所给出的射影表示对于相对丰沛丛及
HilbertConstruction 中极化阿贝尔数据的几何纤维的具体推论。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}

/-- 固有概形上的相对丰沛丛在基底的每个仿射开集上
都给出射影表示。 -/
def Line.Bundles.LineBundle.IsRelativelyAmple.localProjectivePresentation {L : Line.Bundles.LineBundle X}
    {f : X ⟶ S} (hL : L.IsRelativelyAmple f) [IsProper f]
    (U : S.Opens) (hU : IsAffineOpen U) :
    Projective.ProjectivePresentations.ProjectivePresentation (Over.mk (f ∣_ U)) := by
  have : IsAffine U.toScheme := hU
  exact (hL U hU).projectivePresentation (f ∣_ U)

/-- 极化数据中的正性使每个几何阿贝尔纤维
都有一个实际的射影表示。 -/
theorem PolarizationData.Polarization.geometricFiber_projectivePresentation {D : Dual.Data.DualAbelianData A}
    {δ : Fin g → ℕ} (p : PolarizationData.Polarization D δ) (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) :
    Nonempty (Projective.ProjectivePresentations.ProjectivePresentation (A.pullback s).scheme) := by
  obtain ⟨L, hL, _⟩ := p.positive K s
  exact hL.exists_projectivePresentation (A.pullback s).scheme.hom

/-- 为带满水平结构的极化对象的一个几何纤维选定的闭嵌入。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.geometricFiber_projectivePresentation
    {δ : Fin g → ℕ} {N : ℕ} (M : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
    Projective.ProjectivePresentations.ProjectivePresentation (M.abelian.pullback s).scheme :=
  (M.polarization.geometricFiber_projectivePresentation K s).some

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
