module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticSymphony

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

/-- 每个有限阿贝尔 p 群都可实现为 ℚ 上某个阿贝尔簇的
Tate–Shafarevich 群的整个 p 准素部分。
商群 Z/B 是在各处局部平凡的连续
1 余循环所成的群模去余边界所得的群。 -/
theorem prescribed_sha (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D]
    (hD : ∃ n : ℕ, Nat.card D = p.val ^ n) :
    ∃ A : Points ℚ, A.IsAV ∧ Nonempty (Completions ℚ) ∧
      ∀ C : Completions ℚ, ∃ (Z : AddSubgroup (Galois ℚ → A.geom)) (B : AddSubgroup Z),
        (∀ z, z ∈ Z ↔ LocallySplit A C z) ∧
        (∀ z : Z, z ∈ B ↔ ∃ x : A.geom, ∀ σ, z.val σ = A.act σ x - x) ∧
        Nonempty (D ≃+ AddCommGroup.primaryComponent (Z ⧸ B) p.val) := by
  obtain ⟨_, h⟩ := Quintic.symphony
  obtain ⟨_, _, A, _, _, _, hA, _, iso⟩ := h.norm.realization p D hD
  refine ⟨A, hA, Completions.nonempty ℚ, fun C =>
    ⟨Sel.cocycles A C ⊤, Sel.boundaries A C ⊤, ?_, ?_, iso C⟩⟩
  · exact fun _ => ⟨fun hz => hz.1, fun hz => ⟨hz, fun _ => trivial⟩⟩
  · exact fun _ => ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
