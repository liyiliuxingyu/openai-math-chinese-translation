import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.SectionExtension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 整体延拓 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 有限多个局部函数的一致正次数整体延拓。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {Y : Scheme.{u}} [CompactSpace Y] [Y.IsSeparated]

/-- 对超过某个正阈值的每个次数都可作整体延拓。 -/
theorem Line.Bundles.LineBundle.section_extension_eventually (L : Line.Bundles.LineBundle Y)
    (s : Line.Bundles.structureModule Y ⟶ L.sheaf) (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    ∃ (n : ℕ) (_ : 0 < n), ∀ m : ℕ, n ≤ m →
      ∃ a : Line.Bundles.structureModule Y ⟶ TensorPower.PowerSheaf.tensorPowerModule L.sheaf m, Global.SectionExtension.PowerExtends s r m a := by
  obtain ⟨n, hn, a, ha⟩ := L.section_extension s r
  refine ⟨n, hn, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a ≫ Power.SectionTransitions.powerSectionTransition s n k, Global.SectionExtension.PowerExtends.transition s r n k a ha⟩

/-- 有限多个函数即使定义在不同的非零开集上，也可以
在同一个正次张量幂中取到整体分子。 -/
theorem Line.Bundles.LineBundle.sections_extension_uniform (L : Line.Bundles.LineBundle Y) {ι : Type v} [Finite ι]
    (s : ι → (Line.Bundles.structureModule Y ⟶ L.sheaf))
    (r : ∀ i, Γ((Ample.LineBundles.sectionNonvanishing (s i)).toScheme, ⊤)) :
    ∃ (n : ℕ) (_ : 0 < n) (a : ι → (Line.Bundles.structureModule Y ⟶ TensorPower.PowerSheaf.tensorPowerModule L.sheaf n)),
      ∀ i, Global.SectionExtension.PowerExtends (s i) (r i) n (a i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose n _hn h using fun i => L.section_extension_eventually (s i) (r i)
  let m := Finset.univ.sup n + 1
  have hm (i : ι) : n i ≤ m :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (Nat.le_succ _)
  choose a ha using fun i => h i m (hm i)
  exact ⟨m, Nat.zero_lt_succ _, a, ha⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
