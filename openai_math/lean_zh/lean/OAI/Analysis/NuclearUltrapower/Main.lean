import OAI.Analysis.NuclearUltrapower.Obstruction
import OAI.Analysis.NuclearUltrapower.CuntzNuclearity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

section

noncomputable section
namespace NuclearUltrapower

/-- 完整表述原文主定理，包括其中明确列出的 Cuntz 代数 O₂ 的
推论。两个泛 C*-代数均已构造，并且已实际证明 O₂ 具有核性。
目标代数和自由超滤子可任取。 -/
theorem main_no_embedding : MainStatementWithCuntzCorollary.{0} := by
  obtain ⟨A,ι,hfull,hsep,hno⟩ := main_statement
  refine ⟨A,ι,hfull,hsep,hno,CuntzUniversal.bundled,CuntzUniversal.generator,
    CuntzUniversal.universal,?_⟩
  exact hno CuntzUniversal.bundled CuntzUniversal.nuclear

end NuclearUltrapower
end
end

end OAI
