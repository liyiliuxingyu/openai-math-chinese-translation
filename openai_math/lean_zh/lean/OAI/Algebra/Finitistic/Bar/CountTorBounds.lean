import OAI.Algebra.Finitistic.Bar.CountHomologyDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits TrivSqZeroExt
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local notation "A" => TrivSqZeroExt D X
local instance : Module A N := inflatedModule D X N
local instance : IsScalarTower k A N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)
local notation "S" => SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)
local notation "T" => tensorBarComplex k A D N (fstHom k D X)

/-- 用整数分次导出范畴中的原计数对象表述实际换基 Tor 群
逐次消失的充要条件。 -/
theorem baseChangeTor_zero_iff_counts (n : ℕ) :
    IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of A N)) ↔
      ∀ r, IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj (S r))) := by
  constructor
  · intro hz r
    by_contra hr
    exact baseChangeTor_nonzero_of_count k D X N r n hr hz
  · exact baseChangeTor_zero_of_counts k D X N n

/-- 原各计数分量的同调次数的一致上界给出实际换基 Tor 群的一致上界。
这里用到了 Native 中给出的计数分量的一致次数范围。 -/
theorem baseChangeTor_bounded_of_counts (B : ℕ)
    (h : ∀ r n, B < n →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj (S r)))) :
    ∀ n, B < n →
      IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of A N)) :=
  fun n hn => baseChangeTor_zero_of_counts k D X N n (fun r => h r n hn)

/-- 任意高于 r 次的非零计数分量同调均给出高于 r 次的非零 Tor 群，
无须另造不变量来替换投射维数。 -/
theorem baseChangeTor_nonzero_ge_of_count (r : ℕ)
    (h : ∃ n, r ≤ n ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj (S r)))) :
    ∃ n, r ≤ n ∧
      ¬ IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of A N)) := by
  obtain ⟨n, hn, hnonzero⟩ := h
  exact ⟨n, hn, baseChangeTor_nonzero_of_count k D X N r n hnonzero⟩
end DerivedBar.ParityBridge

end

end OAI
