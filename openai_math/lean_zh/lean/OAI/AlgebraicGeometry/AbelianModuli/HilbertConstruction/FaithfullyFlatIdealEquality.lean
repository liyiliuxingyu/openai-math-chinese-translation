import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 忠实平坦性与理想相等 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FaithfullyFlatIdealEquality

noncomputable section

/-! 忠实平坦拟紧拉回可检测实际理想层是否相等。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- 拉回后的理想为零当且仅当相应态射经由该理想定义的闭子概形分解。 -/
theorem ideal_comap_eq_bot_iff_le_ker (I : X.IdealSheafData) (f : Y ⟶ X) :
    I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [eq_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]

/-- 忠实平坦拟紧基变换可检测零理想。 -/
theorem ideal_eq_bot_of_faithfullyFlat (f : Y ⟶ X) [Flat f] [Surjective f] [QuasiCompact f]
    (I : X.IdealSheafData) (h : I.comap f = ⊥) : I = ⊥ := by
  have hfst : IsIso (pullback.fst f I.subschemeι) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h
  have : IsIso I.subschemeι :=
    MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := f) (g := I.subschemeι) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hfst
  exact I.ker_subschemeι.symm.trans I.subschemeι.ker_eq_bot_of_isIso

/-- 理想之间的包含关系可在忠实平坦拟紧基变换后检验。 -/
theorem ideal_le_of_faithfullyFlat (f : Y ⟶ X) [Flat f] [Surjective f] [QuasiCompact f]
    (I J : X.IdealSheafData) (h : I.comap f ≤ J.comap f) : I ≤ J := by
  let p := pullback.fst f J.subschemeι
  let q := pullback.snd f J.subschemeι
  have hp : (I.comap f).comap p = ⊥ :=
    (ideal_comap_eq_bot_iff_le_ker (I.comap f) p).mpr h
  have hz : (I.comap J.subschemeι).comap q = ⊥ :=
    (I.comap_comp q J.subschemeι).symm.trans
      ((congrArg (fun a => I.comap a) (pullback.condition (f := f) (g := J.subschemeι)).symm).trans
        ((I.comap_comp p f).trans hp))
  have : Flat q := inferInstanceAs (Flat (pullback.snd f J.subschemeι))
  have : Surjective q := inferInstanceAs (Surjective (pullback.snd f J.subschemeι))
  have : QuasiCompact q := inferInstanceAs (QuasiCompact (pullback.snd f J.subschemeι))
  have hzero : I.comap J.subschemeι = ⊥ := ideal_eq_bot_of_faithfullyFlat q _ hz
  exact ((ideal_comap_eq_bot_iff_le_ker I J.subschemeι).mp hzero).trans_eq J.ker_subschemeι

/-- 忠实平坦拟紧拉回能区分理想层。 -/
theorem ideal_comap_injective_of_faithfullyFlat (f : Y ⟶ X) [Flat f] [Surjective f] [QuasiCompact f] :
    Function.Injective (fun I : X.IdealSheafData => I.comap f) := by
  intro I J h
  exact le_antisymm (ideal_le_of_faithfullyFlat f I J h.le)
    (ideal_le_of_faithfullyFlat f J I h.ge)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FaithfullyFlatIdealEquality
