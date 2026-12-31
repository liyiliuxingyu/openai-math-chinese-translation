import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.NumberCoefficients
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 对偶数环的等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.NumberRingEquivalence

noncomputable section

/-! 实际的环等价输运对偶数的两个系数。 -/

def dualNumberRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    DualNumber R ≃+* DualNumber S where
  __ := NumberCoefficients.dualNumberRingMap e.toRingHom
  invFun := NumberCoefficients.dualNumberRingMap e.symm.toRingHom
  left_inv x := TrivSqZeroExt.ext (e.symm_apply_apply x.fst) (e.symm_apply_apply x.snd)
  right_inv x := TrivSqZeroExt.ext (e.apply_symm_apply x.fst) (e.apply_symm_apply x.snd)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.NumberRingEquivalence
