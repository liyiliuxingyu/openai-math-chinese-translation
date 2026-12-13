import OAI.Algebra.Finitistic.Encoding.QuadraticPresentation
import OAI.Algebra.Finitistic.Selection.AuxiliaryGroupAlgebraPresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticPresentation

open GroupAlgebraPresentation in
/-- 将第 3 节的转换应用于第 2 节中给出的具体复群代数。 -/
theorem auxiliaryGroupAlgebra_hasFiniteQuadraticPresentation :
    HasFiniteQuadraticPresentation ℂ (MonoidAlgebra ℂ Presentation.AuxiliaryGroup) :=
  finite_presentation_to_quadratic ℂ auxiliaryGroupAlgebra_hasFinitePresentation

abbrev AuxiliaryOldLetter := GroupAlgebraPresentation.Letter FinitePresentation.SeedGenerator
abbrev AuxiliaryOldEquation := GroupAlgebraPresentation.EquationIndex
  FinitePresentation.SeedGenerator FinitePresentation.finiteRelators

def auxiliaryOriginalRelation (i : AuxiliaryOldEquation) : FreeAlgebra ℂ AuxiliaryOldLetter :=
  GroupAlgebraPresentation.equation ℂ FinitePresentation.SeedGenerator
    FinitePresentation.finiteRelators i - 1

def auxiliaryWordBound : ℕ :=
  Classical.choose (exists_word_bound ℂ AuxiliaryOldLetter auxiliaryOriginalRelation)

theorem auxiliaryWordBound_spec (i : AuxiliaryOldEquation) (w : FreeMonoid AuxiliaryOldLetter)
    (hw : w ∈ (coefficients ℂ AuxiliaryOldLetter (auxiliaryOriginalRelation i)).support) :
    w.toList.length ≤ auxiliaryWordBound :=
  Classical.choose_spec (exists_word_bound ℂ AuxiliaryOldLetter auxiliaryOriginalRelation) i w hw

abbrev AuxiliaryLetter := Letter AuxiliaryOldLetter auxiliaryWordBound
abbrev AuxiliaryEquation := EquationIndex AuxiliaryOldLetter auxiliaryWordBound (κ := AuxiliaryOldEquation)

def auxiliaryRelation : AuxiliaryEquation → FreeAlgebra ℂ AuxiliaryLetter :=
  relation ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound

instance : Finite AuxiliaryLetter := inferInstanceAs (Finite (Letter AuxiliaryOldLetter auxiliaryWordBound))
instance : Finite AuxiliaryEquation := inferInstanceAs
  (Finite (EquationIndex AuxiliaryOldLetter auxiliaryWordBound (κ := AuxiliaryOldEquation)))

theorem auxiliaryRelation_degree (i : AuxiliaryEquation) :
    auxiliaryRelation i ∈ degreeLE ℂ AuxiliaryLetter 2 :=
  relation_degree ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound i

/-- 具体的二次商代数和实际的代数同构，保留已证明稳定的群的
生成元和关系子，并消去字的辅助变量。 -/
def auxiliaryQuadraticEquiv : Original ℂ AuxiliaryLetter auxiliaryRelation ≃ₐ[ℂ]
    MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (quadraticEquiv ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound
    auxiliaryWordBound_spec).trans GroupAlgebraPresentation.auxiliaryGroupAlgebraZeroEquiv

end LittleFinitistic.QuadraticPresentation

end

end OAI
