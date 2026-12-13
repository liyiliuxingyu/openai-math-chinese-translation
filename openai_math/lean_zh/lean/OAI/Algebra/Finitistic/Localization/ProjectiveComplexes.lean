import OAI.Algebra.Finitistic.Localization.BoundedHomotopy
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.ProjectiveComplexes
universe u
variable (B : Type u) [Ring B]

/-- 右 B-模就是反环上的左模。 -/
abbrev RightModule := ModuleCat.{u} Bᵐᵒᵖ

def finiteProjective : ObjectProperty (RightModule B) :=
  fun M => Module.Finite Bᵐᵒᵖ M ∧ Module.Projective Bᵐᵒᵖ M

instance : (finiteProjective B).IsClosedUnderIsomorphisms where
  of_iso e h := by
    let := h.1
    let := h.2
    exact ⟨Module.Finite.equiv e.toLinearEquiv,
      Module.Projective.of_equiv e.toLinearEquiv⟩

instance : (finiteProjective B).ContainsZero where
  exists_zero := ⟨ModuleCat.of Bᵐᵒᵖ PUnit, ModuleCat.isZero_of_subsingleton _,
    by constructor <;> infer_instance⟩

instance : (finiteProjective B).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let M := p.diag.obj (.mk .left)
    let N := p.diag.obj (.mk .right)
    have hM := p.prop_diag_obj (.mk .left)
    have hN := p.prop_diag_obj (.mk .right)
    let := hM.1
    let := hM.2
    let := hN.1
    let := hN.2
    have hp : finiteProjective B (ModuleCat.of Bᵐᵒᵖ (M × N)) :=
      ⟨inferInstance, inferInstance⟩
    apply (finiteProjective B).prop_of_iso _ hp
    exact IsLimit.conePointUniqueUpToIso (ModuleCat.binaryProductLimitCone M N).isLimit
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

instance : (finiteProjective B).IsClosedUnderFiniteProducts := .mk'

/-- 有限生成投射右 B-模的加性范畴。 -/
abbrev Proj := (finiteProjective B).FullSubcategory

instance : HasBinaryBiproducts (Proj B) := .of_hasBinaryProducts

/-- 有限生成投射模的实际有界复形所成的范畴。 -/
abbrev Complex := BoundedHomotopy.Complex (Proj B)

/-- 第 3 节的 K = Kᵇ(proj-B)，其态射为链映射的同伦类。 -/
abbrev K := BoundedHomotopy.K (Proj B)

example : HasBinaryBiproducts (Proj B) := inferInstance
example : IsTriangulated (K B) := inferInstance

/-- 从有界投射复形到其同伦范畴的过渡。 -/
abbrev quotient : Complex B ⥤ K B := BoundedHomotopy.quotient (Proj B)

end LittleFinitistic.ProjectiveComplexes

end

end OAI
