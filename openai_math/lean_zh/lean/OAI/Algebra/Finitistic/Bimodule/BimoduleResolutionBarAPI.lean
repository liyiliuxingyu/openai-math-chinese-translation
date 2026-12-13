import OAI.Algebra.Finitistic.Bimodule.BimoduleBarStalk
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable (P : BiComplex k B) (X : ModuleCat.{u} (Enveloping k B)) (length : ℕ)
variable (ε : P ⟶ bimoduleStalk k B X) (hε : QuasiIso ε)
variable (hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n))
variable (hbound : ∀ n, n < -(length : ℤ) ∨ 0 < n → IsZero (P.X n))

/-- 封装普通辅助构造所提供的实际有界双模解消
接口。增广、拟同构性、投射性和支撑均显式给出。 -/
def ofNonpositiveResolution : AugmentedProjective k B P X where
  data := { lower := -(length : ℤ), upper := 0, bounded := hbound, projective := hproj }
  augmentation := ε
  quasiIso := hε

local notation "R" => ofNonpositiveResolution P X length ε hε hproj hbound

/-- Q_X 的整合接口。施加 chainToIntegerDerived 后，原生整数指标导出函子
与实际的 bar 导出函子自然同构。 -/
def nonpositiveResolutionBarIso :
    DerivedBar.chainToIntegerDerived B ⋙ (R).data.derived ≅
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  nativeBarIso R (zeroDegreeIndex R (by dsimp [ofNonpositiveResolution]; omega) (by rfl))
    (zeroDegreeIndex_eq R (by dsimp [ofNonpositiveResolution]; omega) (by rfl))

/-- 将原文定义的 F^r 作用于原生的零次模，所得对象由第 6 节实际的
带指标多重 bar 复形表示。全部比较数据都已构造。 -/
def nonpositiveResolutionPowerIso (N : ModuleCat.{u} B) (r : ℕ) :
    ((R).data.derived.obj^[r]) (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (eqToIso (nativeIterate_obj R r _)).symm ≪≫
    nativeStalkIndexedIso R (by dsimp [ofNonpositiveResolution]; omega) (by rfl) N r
end LittleFinitistic.BimoduleTotal

end

end OAI
