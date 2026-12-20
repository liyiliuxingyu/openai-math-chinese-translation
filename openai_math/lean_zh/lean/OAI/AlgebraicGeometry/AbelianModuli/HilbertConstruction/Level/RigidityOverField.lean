import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityOverClosed
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.IsomorphismPullbackFaithfulness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldExtensionReflection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域上的刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 利用向代数闭包作基变换的忠实性，证明任意域上保持满水平结构的极化自同构的刚性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem Level.RigidityOverField.polarizedAutomorphisms_subsingleton_overField (hN : 3 ≤ N) :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A A) := by
  let φ : CommRingCat.of K ⟶ CommRingCat.of (AlgebraicClosure K) :=
    CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  let f := Spec.map φ
  have : Flat f := Smooth.FieldExtensionReflection.fieldSpecMap_flat φ
  have : Surjective f := Smooth.FieldExtensionReflection.fieldSpecMap_surjective φ
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.map φ))
  have : Subsingleton (Moduli.Isomorphisms.LevelPreservingIso (A.pullback f) (A.pullback f)) :=
    Level.RigidityOverClosed.polarizedAutomorphisms_subsingleton_overAlgClosed (A.pullback f) hN
  exact (Moduli.Isomorphisms.LevelPreservingIso.pullback_injective f).subsingleton

theorem Moduli.Isomorphisms.LevelPreservingIso.eq_refl_overField (e : Moduli.Isomorphisms.LevelPreservingIso A A) (hN : 3 ≤ N) :
    e = Moduli.Isomorphisms.LevelPreservingIso.refl A := by
  have := Level.RigidityOverField.polarizedAutomorphisms_subsingleton_overField A hN
  exact Subsingleton.elim _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
