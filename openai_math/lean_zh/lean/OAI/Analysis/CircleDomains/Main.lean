import OAI.Analysis.CircleDomains.Theorems
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 共形可去性条件下的圆域单值化与刚性。 -/
open Set CircleDomainRigidity
noncomputable section
namespace Problem047

theorem koebe_circle_domain :
    ∀ U : Set Sphere, IsOpen U → IsConnected U →
      ∃ (V : Set Sphere) (f : Sphere → Sphere),
        IsCircleDomain V ∧ IsConformalEquivalence f U V :=
  CircleDomainRigidity.koebeCircleDomainConjecture

theorem removability_implies_rigidity :
    ∀ (U V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain U → IsCircleDomain V →
      IsConformallyRemovable (frontier U) → IsConformalEquivalence f U V →
      ∃ M : Mobius, ∀ p ∈ U, f p = M • p :=
  CircleDomainRigidity.circleDomainRemovabilityRigidity

end Problem047

end

end OAI
