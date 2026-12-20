import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 交叠部分的等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapEquivalence

noncomputable section

/-! Grassmann 概形的坐标图交叠部分的两种坐标描述之间的自然等价。 -/

open _root_.CategoryTheory

universe u

variable {A : Type u} [CommRing A] {k l : ℕ}

/-- 对交叠部分的一点变换标架后，就得到反向交叠部分的一个合法点。 -/
theorem grassmannPermute_reverse_valid (c : Charts.GrassmannChart A (Fin l → A) k)
    (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation A τ).toLinearMap)) :
    Function.Bijective ((Charts.grassmannQuotientChartEquiv (Charts.GrassmannChart.permute c τ h)).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation A τ.symm).toLinearMap) := by
  rw [← Chart.PermutationCoherence.chartCoordinatePermutation_symm]
  exact (Charts.grassmannQuotientChartEquiv c).transition_inverse_bijective (Chart.CoordinatePermutations.chartCoordinatePermutation A τ) h

/-- 逆转标架变换就恢复了商坐标图中的初始点。 -/
theorem grassmannPermute_reverse (c : Charts.GrassmannChart A (Fin l → A) k)
    (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation A τ).toLinearMap)) :
    Charts.GrassmannChart.permute (Charts.GrassmannChart.permute c τ h) τ.symm
      (grassmannPermute_reverse_valid c τ h) = c := by
  apply Charts.grassmannQuotientChartEquiv.injective
  change ((Charts.grassmannQuotientChartEquiv c).transition (Chart.CoordinatePermutations.chartCoordinatePermutation A τ).toLinearMap h).transition
    (Chart.CoordinatePermutations.chartCoordinatePermutation A τ.symm).toLinearMap _ = Charts.grassmannQuotientChartEquiv c
  simpa only [Chart.PermutationCoherence.chartCoordinatePermutation_symm] using
    (Charts.grassmannQuotientChartEquiv c).transition_inverse (Chart.CoordinatePermutations.chartCoordinatePermutation A τ) h

/-- 交叠部分两种描述之间的逐点等价。 -/
def grassmannOverlapPointEquiv (τ : Equiv.Perm (Fin k ⊕ Fin l)) :
    LocalizationChartParameters.GrassmannOverlapPoint τ A ≃ LocalizationChartParameters.GrassmannOverlapPoint τ.symm A where
  toFun c := ⟨Charts.GrassmannChart.permute c.val τ c.property, grassmannPermute_reverse_valid c.val τ c.property⟩
  invFun c := ⟨Charts.GrassmannChart.permute c.val τ.symm c.property,
    grassmannPermute_reverse_valid c.val τ.symm c.property⟩
  left_inv c := Subtype.ext (grassmannPermute_reverse c.val τ c.property)
  right_inv c := Subtype.ext (grassmannPermute_reverse c.val τ.symm c.property)

/-- 交叠部分的等价关于系数代数是自然的。 -/
def grassmannOverlapFunctorIso (R : Type u) [CommRing R] (τ : Equiv.Perm (Fin k ⊕ Fin l)) :
    OverlapFunctor.grassmannOverlapFunctor R τ ≅ OverlapFunctor.grassmannOverlapFunctor R τ.symm :=
  NatIso.ofComponents (fun A => (grassmannOverlapPointEquiv (A := A) τ).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro c
    exact Subtype.ext (Charts.GrassmannChart.permute_naturality f.hom.toRingHom c.val τ c.property).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapEquivalence
