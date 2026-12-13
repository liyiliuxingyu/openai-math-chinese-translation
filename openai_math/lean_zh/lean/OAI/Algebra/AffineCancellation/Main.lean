import OAI.Algebra.AffineCancellation.Dimension
import OAI.Algebra.AffineCancellation.EquivariantLift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace ComplexCancellation
/-- 该超曲面的代数不是 ℂ 上的多项式代数。 -/
theorem nonpolynomiality : ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) := by
  rintro ⟨e⟩
  obtain ⟨i,r,D,hi,hrn,hr,hD,hDn,hDr⟩ := Rees.positive_invariant_of_polynomial e
  obtain ⟨c,E,hcn,hE,hEn,he,hcomm⟩ := PolynomialTorsor.exists_equivariant_lift D hD hDn
  let w := Bundle.pullback r
  have hw : w ≠ 0 := by
    intro hz
    apply hrn
    exact Bundle.pullback_injective (by simpa only [map_zero] using hz)
  have hwg : w ∈ Bundle.valuationPieces i := Bundle.pullback_graded i r hr
  have hEw : E w=0 := by rw [he,hDr,mul_zero,map_zero]
  obtain ⟨j,hjn,_hb,hjln⟩ := GradedLND.highest Bundle.valuationPieces E hEn hE
  have hcw : GradedLND.component Bundle.valuationPieces E j w=0 := by
    rw [GradedLND.component_of_mem Bundle.valuationPieces E j hwg,hEw,map_zero]
  exact Bundle.no_positive_invariant (GradedLND.component Bundle.valuationPieces E j)
    hjln hjn j
    (fun _ _ hz => GradedLND.component_homogeneous Bundle.valuationPieces E j hz)
    (GradedLND.component_commute Bundle.valuationPieces E Bundle.fiberEuler
      Bundle.fiberEuler_homogeneous hcomm j)
    w hw i hi hwg hcw

/-- 一个四维复整环，其柱体对应的代数是多项式代数，但该整环本身不是多项式代数。 -/
theorem main : MainStatement :=
  ⟨finiteType,domain,dimension,stabilization,nonpolynomiality⟩
end ComplexCancellation

end

end OAI
