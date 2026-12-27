import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.FamilySmoothOpen
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ParameterPoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 参数空间 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.Parameter

noncomputable section

/-! 光滑 Hilbert 参数空间是给定 Hilbert 参数空间的实际开子概形，并带有一个光滑泛族。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def smoothHilbertParameter (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) : Over S :=
  Open.ParameterPoints.openParameterScheme (Hilbert.ParameterScheme.hilbertParameterScheme S n P) (Hilbert.ParameterScheme.hilbertUniversalFamily S n P).smoothBaseOpen

def smoothHilbertParameterInclusion (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    smoothHilbertParameter S n P ⟶ Hilbert.ParameterScheme.hilbertParameterScheme S n P :=
  Open.ParameterPoints.openParameterInclusion (Hilbert.ParameterScheme.hilbertParameterScheme S n P) (Hilbert.ParameterScheme.hilbertUniversalFamily S n P).smoothBaseOpen

def smoothHilbertUniversalFamily (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    RelativeProjective.Families.RelativeProjectiveHilbertFamily (smoothHilbertParameter S n P).left n P :=
  (Hilbert.ParameterScheme.hilbertUniversalFamily S n P).pullback (smoothHilbertParameterInclusion S n P).left

theorem smoothHilbertUniversalFamily_smooth (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    Smooth (smoothHilbertUniversalFamily S n P).family.scheme.hom := by
  apply ((Hilbert.ParameterScheme.hilbertUniversalFamily S n P).pullback_smooth_iff_range (smoothHilbertParameterInclusion S n P).left).mpr
  rintro _ ⟨t, rfl⟩
  exact t.property

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.Parameter
