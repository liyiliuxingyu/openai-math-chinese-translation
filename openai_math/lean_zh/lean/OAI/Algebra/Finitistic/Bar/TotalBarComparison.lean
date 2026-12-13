import OAI.Algebra.Finitistic.Bar.TotalMap
import OAI.Algebra.Finitistic.Bar.TwoSidedBarFunctor
import OAI.Algebra.Finitistic.Bar.TotalBarTensor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Preadditive
open scoped TensorProduct
noncomputable section
namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "c" => ComplexShape.down ℕ

/-- 逐项给出的平衡张量积与自由张量积之间的比较是双复形的同构。 -/
def tensorBarBicomplexIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    mapBicomplex (tensorFunctor k D X) (barBicomplex k D Z) ≅
      twoSidedBarBicomplex k D X Z :=
  (HomologicalComplex₂.flipFunctor _ c c).mapIso
    ((NatIso.mapHomologicalComplex (freeBarTensorNatIso k D X) c).app Z)

/-- 非负次链复形上显式构造的双侧 bar 总复形。 -/
def explicitBarTotal (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    ChainComplex (ModuleCat.{u} D) ℕ :=
  (twoSidedBarBicomplex k D X Z).total c

/-- 对整个输入作解消后取平衡张量积，恰好得到显式构造的
双侧 bar 总复形。只需有限对角和，X 无须平坦。 -/
def tensorTotalExplicitIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    (tensorTotalFunctor k D X).obj Z ≅ explicitBarTotal k D X Z :=
  totalMapIso (tensorFunctor k D X) (barBicomplex k D Z) ≪≫
    HomologicalComplex₂.total.mapIso (tensorBarBicomplexIso k D X Z) c

/-- 显式双复形中由端点面映射减去其余面映射得到的实际水平面映射。 -/
theorem explicitBar_horizontal (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q : ℕ) (x : X) (z : term k D (Z.X q) (i+1)) :
    (((twoSidedBarBicomplex k D X Z).d (i+1) i).f q).hom (x ⊗ₜ[k] z) =
      collapse k D X (term k D (Z.X q) i) (x ⊗ₜ[k] z) -
        x ⊗ₜ[k] differential k D (Z.X q) i z := by
  rw [twoSidedBarBicomplex_d₁]
  exact barDifferential_tmul k D X (Z.X q) i x z

/-- 实际的垂直微分将输入微分作用于最后一个因子。 -/
theorem explicitBar_vertical (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q q' : ℕ) :
    ((twoSidedBarBicomplex k D X Z).X i).d q q' =
      ModuleCat.ofHom (barTermMap k D X (Z.d q q') i) := rfl

/-- 显式总复形中的水平微分。 -/
theorem explicitBarTotal_d₁_succ (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q n : ℕ) (h : i+q=n) :
    (twoSidedBarBicomplex k D X Z).d₁ c (i+1) q n =
      ModuleCat.ofHom (barDifferential k D X (Z.X q) i) ≫
        (twoSidedBarBicomplex k D X Z).ιTotal c i q n h := by
  rw [HomologicalComplex₂.d₁_eq _ _ (by rfl : (c).Rel (i+1) i) q n h]
  change (1 : ℤˣ) • (_ ≫ _) = _
  rw [one_smul, twoSidedBarBicomplex_d₁]
  rfl

/-- 标准的垂直总复形符号，独立于计数微分。 -/
theorem explicitBarTotal_d₂_succ (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q n : ℕ) (h : i+q=n) :
    (twoSidedBarBicomplex k D X Z).d₂ c i (q+1) n =
      ((-1 : ℤˣ)^i) • (ModuleCat.ofHom (barTermMap k D X (Z.d (q+1) q) i) ≫
        (twoSidedBarBicomplex k D X Z).ιTotal c i q n h) := by
  rw [HomologicalComplex₂.d₂_eq _ _ i (by rfl : (c).Rel (q+1) q) n h]
  rfl

@[simp] theorem explicitBarTotal_d₁_zero (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (q n : ℕ) : (twoSidedBarBicomplex k D X Z).d₁ c 0 q n = 0 := by
  apply HomologicalComplex₂.d₁_eq_zero
  simp

@[simp] theorem explicitBarTotal_d₂_zero (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i n : ℕ) : (twoSidedBarBicomplex k D X Z).d₂ c i 0 n = 0 := by
  apply HomologicalComplex₂.d₂_eq_zero
  simp
end DerivedBar.BimoduleTensor

end

end OAI
