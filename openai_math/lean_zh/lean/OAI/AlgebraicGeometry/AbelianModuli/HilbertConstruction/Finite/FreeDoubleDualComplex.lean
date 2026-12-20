import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.DualFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 自由复形的双重对偶 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FreeDoubleDualComplex

noncomputable section

/-! 有限自由复形通过求值与其双重对偶典范同构，且这一同构与所有微分相容。对称的对偶形状完全保持原来的指标形状。 -/
open _root_.CategoryTheory
universe u v
variable {R : Type u} [CommRing R] {ι : Type v} {c : ComplexShape ι}

def dualModuleComplexSymm (K : HomologicalComplex (ModuleCat.{u} R) c.symm) :
    HomologicalComplex (ModuleCat.{u} R) c :=
  ((HilbertConstruction.Module.DualFunctor.moduleDualFunctor R).mapHomologicalComplex c).obj K.opSymm

def finiteFreeDoubleDualComplexIso (C : HomologicalComplex (ModuleCat.{u} R) c)
    (hfin : ∀ i, Module.Finite R (C.X i)) (hfree : ∀ i, Module.Free R (C.X i)) :
    C ≅ dualModuleComplexSymm (HilbertConstruction.Module.DualFunctor.dualModuleComplex C) := by
  letI (i : ι) : Module.Finite R (C.X i) := hfin i
  letI (i : ι) : Module.Free R (C.X i) := hfree i
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => (Module.evalEquiv R (C.X i)).toModuleIso) ?_
  intro i j _
  apply ModuleCat.hom_ext
  ext x
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FreeDoubleDualComplex
