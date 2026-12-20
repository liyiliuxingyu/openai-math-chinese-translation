import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射的下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.MorphismDescent

noncomputable section

/-! 平坦性本身在忠实平坦拟紧基变换下可下降。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry TensorProduct

universe u

private theorem flat_of_faithfullyFlat_tensor (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
    (hB : (algebraMap R B).FaithfullyFlat)
    (hA : (algebraMap B (B ⊗[R] A)).Flat) : (algebraMap R A).Flat := by
  have : Module.FaithfullyFlat R B := (RingHom.faithfullyFlat_algebraMap_iff).mp hB
  have : Module.Flat B (B ⊗[R] A) := (RingHom.flat_algebraMap_iff).mp hA
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_tensorProduct R A B)

/-- 平坦环同态可沿忠实平坦环同态下降。 -/
theorem ringFlat_codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  apply RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso
  exact flat_of_faithfullyFlat_tensor

/-- 平坦概形态射在忠实平坦拟紧基变换下可下降。 -/
instance flat_descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@Flat.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat ringFlat_codescendsAlong_faithfullyFlat

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.MorphismDescent
