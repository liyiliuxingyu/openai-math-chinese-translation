import OAI.Algebra.Finitistic.Bar.TotalBarContraction
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Z : ChainComplex (ModuleCat.{u} A) ℕ)
local notation "c" => ComplexShape.down ℕ
local notation "F" => moduleForgetAdd A
local notation "P" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotal k A Z)
local notation "Q" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) Z
local notation "π" => CategoryTheory.Functor.map
  (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotalAugmentation k A Z)

/-- 插入单位元给出总增广的实际加性链截面。 -/
def barTotalSection : Q ⟶ P where
  f := barTotalSectionF k A Z
  comm' i j h := by
    change j+1=i at h
    subst i
    exact barTotalSectionF_comm k A Z j

/-- 显式的加性收缩及其次数条件。 -/
def barTotalHomotopy : Homotopy (𝟙 P) (π ≫ barTotalSection k A Z) where
  hom i j := if h : i+1=j then barTotalH k A Z i ≫ ((P).XIsoOfEq h).hom else 0
  zero i j h := by
    change ¬ i+1=j at h
    exact dite_eq_right h
  comm i := by
    rw [prevD_eq _ (by rfl : (c).Rel (i+1) i)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), zero_add]
      exact (barTotalH_identity_zero k A Z).symm
    | succ n =>
      rw [dNext_eq _ (by rfl : (c).Rel (n+1) n)]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      exact (barTotalH_identity_succ k A Z n).symm

/-- 遗忘 A-作用后，总增广为同伦等价。
逆映射和同伦通过显式插入单位元给出，无须 A-线性分裂。 -/
def barTotalAdditiveEquiv : HomotopyEquiv P Q where
  hom := π
  inv := barTotalSection k A Z
  homotopyHomInvId := (barTotalHomotopy k A Z).symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext n
    exact barTotalSectionF_augmentation k A Z n)

/-- 对每个非负次链复形输入，实际的 D-线性 bar 总增广都是拟同构，
无须假设输入投射或平坦。 -/
instance barTotalAugmentation_quasiIso : QuasiIso (barTotalAugmentation k A Z) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (barTotalAugmentation k A Z) (moduleForgetAdd A)]
  exact (barTotalAdditiveEquiv k A Z).quasiIso_hom

/-- 直接沿 n ↦ -n 作延拓，得到原文中的上有界上链模型。 -/
def barTotalCochain : CochainComplex (ModuleCat.{u} A) ℤ :=
  (barTotal k A Z).extend ComplexShape.embeddingDownNat

/-- 已证明总复形各项投射，由此可知上链延拓是 K-投射的。 -/
instance barTotalCochain_isKProjective : (barTotalCochain k A Z).IsKProjective := by
  let : ∀ n, Projective ((barTotal k A Z).X n) := barTotal_projective k A Z
  exact inferInstanceAs (CochainComplex.IsKProjective ((barTotal k A Z).extend ComplexShape.embeddingDownNat))
end DerivedBar

end

end OAI
