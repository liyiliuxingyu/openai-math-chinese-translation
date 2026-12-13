import OAI.Geometry.LatticeCovering.Assembly
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 对所有至少为二维的空间，给出无条件的一致单格覆盖界。
充分大维数下的界来自已证明的分析与几何构造。再将剩余有限多个维数的
情形吸收到常数中，便得到适用于所有维数的同一个绝对常数。 -/

noncomputable section

namespace SingleLatticeCovering
open MeasureTheory
open scoped Pointwise











theorem single_lattice_covering :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (Space n)), IsConvexBody K →
        ∃ (L : Submodule ℤ (Space n)) (_ : DiscreteTopology L),
          IsZLattice ℝ L ∧ LatticeCovers K L ∧
            (volume K).toReal / ZLattice.covolume L ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C,hC,h⟩ := Assembly.eventual_single_lattice_covering
  obtain ⟨C',hC',h'⟩ := FiniteDimensions.absorb_finitely_many_dimensions ⟨C,h⟩
  exact ⟨C',hC',fun n hn K hK => h' n hn K hK.1 hK.2.1 hK.2.2⟩


end SingleLatticeCovering



end

end OAI
