import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.DualFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ShortComplexEndpointHomotopy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 短复形的同伦 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.ShortComplexHomotopy

noncomputable section

/-! 将短复形的同伦等价反向并应用具体的模对偶，仍保留相应的同调比较，无须对偶性满足任何正合性假设。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u v

def shortComplexHomotopyEquivOp
    {V : Type u} [Category.{v} V] [Preadditive V]
    {S T : ShortComplex V} (e : ShortComplex.HomotopyEquiv S T) :
    ShortComplex.HomotopyEquiv S.op T.op where
  hom := ShortComplex.opMap e.inv
  inv := ShortComplex.opMap e.hom
  homotopyHomInvId := e.homotopyHomInvId.op
  homotopyInvHomId := e.homotopyInvHomId.op

def dualShortComplexHomotopyEquiv
    {R : Type u} [CommRing R] {S T : ShortComplex (ModuleCat.{u} R)}
    (e : ShortComplex.HomotopyEquiv S T) :
    ShortComplex.HomotopyEquiv (Module.DualFunctor.dualModuleShortComplex S) (Module.DualFunctor.dualModuleShortComplex T) :=
  ShortComplexEndpointHomotopy.LocalSectionLifting.shortComplexHomotopyEquivMap (Module.DualFunctor.moduleDualFunctor R)
    (shortComplexHomotopyEquivOp e)

theorem dualShortComplex_exact_iff_of_homotopyEquiv
    {R : Type u} [CommRing R] {S T : ShortComplex (ModuleCat.{u} R)}
    (e : ShortComplex.HomotopyEquiv S T) :
    (Module.DualFunctor.dualModuleShortComplex S).Exact ↔ (Module.DualFunctor.dualModuleShortComplex T).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, ShortComplex.exact_iff_isZero_homology]
  exact (ShortComplexEndpointHomotopy.LocalSectionLifting.shortComplexHomotopyEquivHomologyIso
    (dualShortComplexHomotopyEquiv e)).isZero_iff

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.ShortComplexHomotopy
