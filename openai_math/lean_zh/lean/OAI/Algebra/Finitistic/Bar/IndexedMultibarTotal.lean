import OAI.Algebra.Finitistic.Bar.ModuleMultibarCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TensorProduct
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local notation "Z" => (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)
local notation "B" => leadingBarSequence k D X
local notation "F" => flatLeadingMultibar k D X Z

abbrev indexedModule (r n : ℕ) : ModuleCat.{u} D :=
  ModuleCat.of D (⨁ p : Multibar.Indexed.Shape (r+n) r,
    Multibar.Indexed.outerTensor k D X N p)

/-- 在精确的 Shape 坐标下独立递归定义的多重 bar 面映射。
这里使用 RecursiveTotal 的水平及竖直微分，
无须使用计数复形的微分。 -/
def indexedDifferential (r n : ℕ) : indexedModule k D X N r (n+1) ⟶ indexedModule k D X N r n :=
  (moduleFlatCoordinates k D X N r (n+1)).inv ≫
    (F r).d (n+1) n ≫ (moduleFlatCoordinates k D X N r n).hom

theorem indexedDifferential_sq (r n : ℕ) :
    indexedDifferential k D X N r (n+1) ≫ indexedDifferential k D X N r n = 0 := by
  simp only [indexedDifferential, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((F r).d (n+2) (n+1)), HomologicalComplex.d_comp_d,
    zero_comp, comp_zero]

/-- 精确的张量块坐标，采用未移位的多重 bar 总次数 n。 -/
def indexedMultibar (r : ℕ) : ChainComplex (ModuleCat.{u} D) ℕ :=
  ChainComplex.of (indexedModule k D X N r) (indexedDifferential k D X N r)
    (indexedDifferential_sq k D X N r)

/-- 从精确的张量块直和到递归展平模型的链同构。 -/
def indexedFlatIso (r : ℕ) : indexedMultibar k D X N r ≅ F r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (moduleFlatCoordinates k D X N r n).symm)
    (by
      intro i j hij
      change j+1=i at hij
      subst i
      change (moduleFlatCoordinates k D X N r (j+1)).inv ≫ (F r).d (j+1) j =
        (indexedMultibar k D X N r).d (j+1) j ≫ (moduleFlatCoordinates k D X N r j).inv
      simp only [indexedMultibar, ChainComplex.of_d, indexedDifferential,
        Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- 用具体的链同构将递归首部总复形展平为与平方零计数分解中
相同的以 Shape 为指标的块张量。 -/
def indexedLeadingIso (r : ℕ) : indexedMultibar k D X N r ≅
    barTotal k D (explicitMultibar k D X r Z) :=
  indexedFlatIso k D X N r ≪≫ flatLeadingMultibarIso k D X Z r

/-- 在以 Shape 为指标的具体块坐标中，给出递归生成元上的
精确带符号微分公式。竖直面映射含有因子 (-1)^i。 -/
theorem indexedDifferential_on_generator (r n i q : ℕ) (h : i+q=n+1) (t : Index r q) :
    lof (B r) Z (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩ ≫
      (moduleFlatCoordinates k D X N r (n+1)).hom ≫ indexedDifferential k D X N r n =
    (horizontal (B r) Z r n i q h t +
      vertical (B r) Z r n i q h t (differential (B r) Z r)) ≫
        (moduleFlatCoordinates k D X N r n).hom := by
  dsimp only [indexedDifferential]
  erw [Iso.hom_inv_id_assoc]
  simp only [flatLeadingMultibar, flatComplex, ChainComplex.of_d]
  change lof (B r) Z (r+1) (n+1) _ ≫ differential (B r) Z (r+1) n ≫ _ = _
  rw [lof_differential_succ_assoc]
  rfl

/-- 精确的带指标块复形表示实际的导出张量积迭代。
未假设计数分裂或任何关于投射维数的结论。 -/
def derivedIterateIndexedIso (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (indexedMultibar k D X N r) :=
  derivedIterateFlatIso k D X Z r ≪≫ (chainQ D).mapIso (indexedFlatIso k D X N r).symm
end DerivedBar.RecursiveTotal

end

end OAI
