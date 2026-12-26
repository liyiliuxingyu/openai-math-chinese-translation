import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DifferentialCoefficientIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 秩一微分的系数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RankOneDifferentialCoefficients

noncomputable section

/-! 若微分的源为带有指定生成元的秩一自由模，则它的整个系数理想由这单个生成元的像的坐标生成。 -/
open _root_.Module
universe u

theorem differentialCoefficientIdeal_of_rank_one_source
    {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {ι κ : Type u}
    (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) (e : R ≃ₗ[R] M) :
    DifferentialCoefficientIdeal.differentialCoefficientIdeal b c f = Ideal.span (Set.range fun i : κ => c.repr (f (e 1)) i) := by
  let b' : Basis (ULift.{u} Unit) R M := (Basis.singleton (ULift.{u} Unit) R).map e
  rw [DifferentialCoefficientIdeal.differentialCoefficientIdeal_basis_independent b c f b' c]
  apply congrArg Ideal.span
  ext r
  constructor
  · rintro ⟨⟨i, j⟩, hr⟩
    refine ⟨j, ?_⟩
    simpa only [b', Basis.map_apply, Basis.singleton_apply] using hr
  · rintro ⟨j, hr⟩
    refine ⟨(⟨()⟩, j), ?_⟩
    simpa only [b', Basis.map_apply, Basis.singleton_apply] using hr

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RankOneDifferentialCoefficients
