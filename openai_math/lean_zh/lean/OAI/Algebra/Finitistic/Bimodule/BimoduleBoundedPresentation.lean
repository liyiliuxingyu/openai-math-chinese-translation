import OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedPresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotalPresentation
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B)

instance projectiveDegrees {l : ℕ} (p : Fin l → ℤ)
    [hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) n)] :
    ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (p i)) :=
  fun i => hproj (p i)

variable (data : BimoduleTotal.BoundedProjective k B P) (length : ℕ)
local notation "p" => OrdinarySimulation.TensorResolution.finiteDegrees length
local notation "hp" => OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length

/-- 具有这些端点的任意原生有界模型都恰好使用通常的有限次数列表。 -/
def boundedNonpositiveTotalIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    BimoduleComplexTensor.totalFunctor k B B P p hp ≅
      BimoduleTotal.functor k B P data.degrees
        (BimoduleTotal.intervalDegrees_strictMono data.lower data.upper) := by
  dsimp only [BimoduleTotal.BoundedProjective.degrees]
  rw [hlo, hhi]
  exact nonpositiveTotalFunctorIso k B P length

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) n)]

/-- 对平移后的 P 和 Q_X 均适用的一般比较。比较同一个有界复形的
两种表示，无须增广或目标模。 -/
def boundedNonpositiveDerivedIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    BimoduleComplexTensor.derivedTotal k B B P p hp ≅ data.derived :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).preimageIso
      (BimoduleComplexTensor.derivedTotalComparison k B B P p hp ≪≫
        isoWhiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi) DerivedCategory.Q ≪≫
          data.comparison.symm)

/-- 一般有界模型与局部化的精确相容性。 -/
theorem boundedNonpositiveDerivedIso_comparison (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    whiskerLeft DerivedCategory.Q (boundedNonpositiveDerivedIso k B P data length hlo hhi).hom ≫
      data.comparison.hom =
    (BimoduleComplexTensor.derivedTotalComparison k B B P p hp).hom ≫
      whiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi).hom DerivedCategory.Q := by
  have h := (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).map_preimage
      ((BimoduleComplexTensor.derivedTotalComparison k B B P p hp ≪≫
        isoWhiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi) DerivedCategory.Q ≪≫
          data.comparison.symm).hom)
  change whiskerLeft DerivedCategory.Q
    (boundedNonpositiveDerivedIso k B P data length hlo hhi).hom = _ at h
  rw [h]
  simp

/-- 自函子之间的自然比较将对象映射的各次实际迭代等同起来。 -/
def powerObjIso {C : Type*} [Category C] {F G : C ⥤ C} (e : F ≅ G) :
    (r : ℕ) → (Y : C) → (F.obj^[r]) Y ≅ (G.obj^[r]) Y
  | 0, Y => Iso.refl Y
  | r+1, Y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact e.app _ ≪≫ G.mapIso (powerObjIso e r Y)

/-- 对 [-length,0] 上表示同一复形的任意有界模型直接转移迭代。 -/
def boundedNonpositivePowerIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0)
    (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((BimoduleComplexTensor.derivedTotal k B B P p hp).obj^[r]) Y ≅
      (data.derived.obj^[r]) Y :=
  powerObjIso (boundedNonpositiveDerivedIso k B P data length hlo hhi) r Y
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
