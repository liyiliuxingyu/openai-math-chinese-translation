import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 秩一基的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.RankOneBasisTransport

noncomputable section

/-! 典范局部化的一组实际的秩一基可转移到局部化环与局部化模的任意实现上。 -/

def localizedRankOneBasisTransport {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) {R' M' : Type*} [CommRing R'] [Algebra R R'] [IsLocalization S R']
    [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']
    (f : M →ₗ[R] M') [IsLocalizedModule S f]
    (e : LocalizedModule S M ≃ₗ[Localization S] Localization S) : M' ≃ₗ[R'] R' :=
  (BasisTransport.localizedBasisTransport S f ((Module.Basis.singleton Unit (Localization S)).map e.symm)).equivFun ≪≫ₗ
    LinearEquiv.funUnique Unit R' R'

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.RankOneBasisTransport
