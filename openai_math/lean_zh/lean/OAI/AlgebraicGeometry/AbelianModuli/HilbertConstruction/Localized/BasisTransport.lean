import Mathlib.RingTheory.Localization.Free
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisTransport

noncomputable section

/-! 典范模局部化的一组基可转移到局部化环与局部化模的任意实现上。 -/
universe u v w z

def localizedBasisTransport {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (S : Submonoid R)
    {R' : Type w} [CommRing R'] [Algebra R R'] [IsLocalization S R']
    {M' : Type z} [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] {ι : Type*}
    (b : Module.Basis ι (Localization S) (LocalizedModule S M)) : Module.Basis ι R' M' := by
  let eR := IsLocalization.algEquiv S (Localization S) R'
  letI : Module (Localization S) M' := Module.compHom M' eR.toRingHom
  haveI : IsScalarTower R (Localization S) M' := by
    constructor
    intro r s m
    change eR (r • s) • m = r • (eR s • m)
    rw [map_smul, smul_assoc]
  let e := IsLocalizedModule.iso S f
  let e' : LocalizedModule S M ≃ₗ[Localization S] M' :=
    { __ := e, toLinearMap := e.toLinearMap.extendScalarsOfIsLocalization S (Localization S) }
  exact (b.map e').mapCoeffs eR.toRingEquiv (fun _ _ => rfl)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisTransport
