import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.Classifier
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 分类态射的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 光滑 Hilbert 分类态射与任意测试概形换基可交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem RelativeProjective.Families.RelativeProjectiveHilbertFamily.pullback_smooth
    {T V : Scheme.{u}} {n : ℕ} {P : Polynomial ℚ}
    (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily T n P) [Smooth F.family.scheme.hom] (f : V ⟶ T) :
    Smooth (F.pullback f).family.scheme.hom :=
  F.family.pullbackAlong_smooth (RelativeProjective.BaseMaps.relativeProjectiveBaseMap f n) f (RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback f n)

theorem SmoothHilbert.ClassifierNaturality.smoothHilbertClassifier_natural
    {S : Scheme.{u}} {T V : Over S} {n : ℕ} {P : Polynomial ℚ}
    (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily T.left n P) [Smooth F.family.scheme.hom] (f : V ⟶ T) :
    letI : Smooth (F.pullback f.left).family.scheme.hom := F.pullback_smooth f.left
    SmoothHilbert.Classifier.smoothHilbertClassifier (F.pullback f.left) = f ≫ SmoothHilbert.Classifier.smoothHilbertClassifier F := by
  have : Smooth (F.pullback f.left).family.scheme.hom := F.pullback_smooth f.left
  symm
  apply SmoothHilbert.Classifier.smoothHilbertClassifier_unique
  exact ((Hilbert.ParameterScheme.hilbertUniversalFamily S n P).pullback_comp (SmoothHilbert.Classifier.smoothHilbertClassifier F).left f.left).symm.trans
    (congrArg (fun H => H.pullback f.left) (SmoothHilbert.Classifier.smoothHilbertClassifier_classifies F))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
