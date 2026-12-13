import OAI.Hierarchy.PrimeFlats
import OAI.Hierarchy.ValiantSeparation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
namespace Hierarchy
namespace Valiant

/-- 在同一个域上，每对相邻的算术复杂性类都严格分离。 -/
theorem strict_inclusions (F : Type*) [Field F] :
    VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F := by
  obtain ⟨formula, program, _⟩ := separations_of_prime_flats prime_flats F
  exact ⟨formula, by simpa only [vp_eq] using program, vp_ssubset_vnp F⟩

end Valiant
end Hierarchy
end OAI
