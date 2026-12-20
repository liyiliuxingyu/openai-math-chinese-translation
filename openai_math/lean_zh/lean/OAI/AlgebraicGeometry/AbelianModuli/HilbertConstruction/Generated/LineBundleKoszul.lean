import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.LineBundleSectionCover
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulAcyclic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的 Koszul 复形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 由有限个整体生成截面构造有界正合的截面 Koszul 复形。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem Finite.GlobalModuleGenerators.HasFiniteGlobalGenerators.exists_acyclic_koszul {X : Scheme.{u}}
    (L : Line.Bundles.LineBundle X) (hL : HilbertConstruction.Finite.GlobalModuleGenerators.HasFiniteGlobalGenerators L.sheaf) :
    ∃ ss : List (Line.Bundles.structureModule X ⟶ L.sheaf), ∀ M : X.Modules,
      (LineBundle.SectionKoszulComplex.lineBundleSectionKoszulComplex L M ss).Acyclic ∧
      ∀ i : ℤ, i < -(ss.length : ℤ) ∨ 0 < i →
        IsZero ((LineBundle.SectionKoszulComplex.lineBundleSectionKoszulComplex L M ss).X i) := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := HilbertConstruction.Finite.GlobalModuleGenerators.HasFiniteGlobalGenerators.lineBundle_section_cover L hL
  let : Finite ι := hι
  let : Fintype ι := Fintype.ofFinite ι
  let ss := (Finset.univ : Finset ι).toList.map s
  refine ⟨ss, ?_⟩
  intro M
  refine ⟨?_, LineBundle.SectionKoszulComplex.lineBundleSectionKoszulComplex_isZero_X L M ss⟩
  apply LineBundle.SectionKoszulAcyclic.lineBundleSectionKoszulComplex_acyclic L M ss
    (fun i => Ample.LineBundles.sectionNonvanishing (s i)) hs
  intro i
  refine ⟨s i, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩
  · exact (Section.Nonvanishing.isIso_pullbackSection_iff (Ample.LineBundles.sectionNonvanishing (s i)).ι (s i)).mp inferInstance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
