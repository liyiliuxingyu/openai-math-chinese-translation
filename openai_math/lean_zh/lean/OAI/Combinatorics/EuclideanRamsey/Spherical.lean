import OAI.Combinatorics.EuclideanRamsey.TensorSphere
import OAI.Combinatorics.EuclideanRamsey.SphereTransport
import OAI.Combinatorics.EuclideanRamsey.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace EuclideanRamsey

/-- 每个由单射给出的有限带指标拉姆齐构型都共球。
这里沿用已有的拉姆齐谓词，允许任意有限着色，
并要求副本保持原构型中各点间的两两距离。结论包括空构型
和单点构型，且对其在环境空间中的仿射包不作任何假设。 -/
theorem ramsey_cospherical {s d : ℕ} (a : Fin s → Space d)
    (ha : Function.Injective a) (hR : Ramsey a) :
    EuclideanGeometry.Cospherical (Set.range a) := by
  by_cases hs0 : s = 0
  · subst s
    refine ⟨0, 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  · by_cases hs1 : s = 1
    · subst s
      refine ⟨a 0, 0, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, dist_self]
    · have hs2 : 2 ≤ s := by omega
      obtain ⟨D, _hD, b, _hb, hab, hspan⟩ :=
        full_affine_representative a hs2 ha
      have hbR : Ramsey b := (ramsey_congruent_iff hab).mp hR
      have hbCriterion : RealCriterion b :=
        ramsey_realCriterion b (by omega) hspan hbR
      have hbSphere : EuclideanGeometry.Cospherical (Set.range b) :=
        realCriterion_cospherical b (by omega) hbCriterion
      exact cospherical_transport a b hspan hab hbSphere

end EuclideanRamsey

end

end OAI
