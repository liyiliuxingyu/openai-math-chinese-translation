import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Normalized.TracePushout
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 环同态的归一化迹 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RingHomNormalizedTrace

noncomputable section

/-! 具体环同态的归一化迹，与推出方块相容。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u

def ringHomNormalizedTrace {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (u : Rˣ) : A → R :=
  @Normalized.AlgebraTrace.normalizedAlgebraTrace R A _ _ f.toAlgebra u

theorem ringHomNormalizedTrace_pushout {R A S B : Type u}
    [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    (f : R →+* A) (g : R →+* S) (k : A →+* B) (l : S →+* B)
    (h : IsPushout (CommRingCat.ofHom g) (CommRingCat.ofHom f)
      (CommRingCat.ofHom l) (CommRingCat.ofHom k))
    {ι : Type*} [Fintype ι] (b : @Module.Basis ι R A _ _ f.toModule)
    (u : Rˣ) (a : A) :
    ringHomNormalizedTrace l (Units.map g u) (k a) = g (ringHomNormalizedTrace f u a) := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R S := g.toAlgebra
  let : Algebra A B := k.toAlgebra
  let : Algebra S B := l.toAlgebra
  let : Algebra R B := (k.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w.symm)
  exact Normalized.TracePushout.normalizedAlgebraTrace_of_isPushout b h u a

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RingHomNormalizedTrace
