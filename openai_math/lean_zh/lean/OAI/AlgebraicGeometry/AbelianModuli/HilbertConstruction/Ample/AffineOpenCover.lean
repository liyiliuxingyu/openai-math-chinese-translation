import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.FiniteFlatCoverDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射开覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在仿射基上，可在对基取任意仿射开覆盖后检验固有概形上的丰沛性。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u v

theorem Line.Bundles.LineBundle.isAmple_of_affine_open_cover
    {S X : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [IsProper p]
    (C : Scheme.OpenCover.{v} S) [∀ i, IsAffine (C.X i)]
    (L : Line.Bundles.LineBundle X) (hL : ∀ i, (L.pullback (pullback.fst p (C.f i))).IsAmple) : L.IsAmple := by
  let D := C.finiteSubcover
  let : Fintype D.I₀ := Fintype.ofFinite D.I₀
  have : Small.{u} D.I₀ := small_map (Fintype.equivFin D.I₀)
  have (i : D.I₀) : IsAffine (D.X i) := by
    change IsAffine (C.X _)
    infer_instance
  apply L.isAmple_of_finite_affine_flat_cover D.X p D.f
  · intro s
    obtain ⟨x, hx⟩ := D.covers s
    exact ⟨D.idx s, x, hx⟩
  · intro i
    exact hL _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
