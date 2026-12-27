import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothDomainReduced
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 整环上的约化性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DomainReduced

noncomputable section

/-! 利用由标准光滑基本开集组成的覆盖，可知整环上的光滑代数是约化的。 -/

universe u v

theorem smooth_domain_isReduced (R : Type u) (S : Type v)
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Algebra.Smooth R S] :
    IsReduced S := by
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R S
  have (x : s) : IsReduced (Localization.Away x.val) := by
    have := h x.val x.property
    exact StandardSmoothDomainReduced.standardSmooth_domain_isReduced R (Localization.Away x.val)
  exact isReduced_of_injective (algebraMap S (Π x : s, Localization.Away x.val))
    (Localization.algebraMap_injective_of_span_eq_top s hs)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DomainReduced
