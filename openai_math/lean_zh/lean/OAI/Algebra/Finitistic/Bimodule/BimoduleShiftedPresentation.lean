import OAI.Algebra.Finitistic.Bimodule.BimoduleBoundedPresentation
import OAI.Algebra.Finitistic.Ordinary.OrdinaryShiftDerivedTensor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotalPresentation
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (b : ℤ) (length : ℕ)
variable [∀ n, Module.Projective Bᵐᵒᵖ ((OrdinarySimulation.underlyingRightComplex P).X n)]

local instance : ∀ n, Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (BimoduleTotal.right k B (P⟦b⟧)) n) :=
  fun n => inferInstanceAs (Module.Projective Bᵐᵒᵖ
    ((OrdinarySimulation.underlyingRightComplex P).X (n+b)))

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable (data : BimoduleTotal.BoundedProjective k B (P⟦b⟧))

/-- 通常的平移导出接口与 [-length,0] 上表示同一平移复形的任意原生模型
一致。无须重新证明或预设任何关于左侧平移与张量积的定理。 -/
def shiftedDerivedIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    OrdinarySimulation.shiftedDerivedTensor P b length ≅ data.derived :=
  boundedNonpositiveDerivedIso k B (P⟦b⟧) data length hlo hhi

/-- 对实际的平移导出函子的每次迭代作相同的比较。 -/
def shiftedPowerIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0)
    (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((OrdinarySimulation.shiftedDerivedTensor P b length).obj^[r]) Y ≅
      (data.derived.obj^[r]) Y :=
  powerObjIso (shiftedDerivedIso P b length data hlo hhi) r Y
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
