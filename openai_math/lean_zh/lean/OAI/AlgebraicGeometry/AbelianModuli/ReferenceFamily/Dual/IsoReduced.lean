import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.VaryingDualOpenFactorization
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 约化后的同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.IsoReduced

noncomputable section

section

/-! 在实际特殊纤维上为同构就给出底空间之间的双射。
此时，局部为开浸入的态射就是同构，
无须预设与整体乘积的等同。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k] {X Y : Over (Spec (.of (DualNumber k)))}
    (f : X ⟶ Y) [IsIso ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f)]

theorem dualMorphism_bijective_of_reductionIso : Function.Bijective f.left := by
  let g := (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f
  have : IsIso g.left := (Over.forget _).map_isIso g
  have hg : Function.Bijective g.left := g.left.homeomorph.bijective
  have hx : Function.Bijective (VaryingDualReduction.dualFamilyReduction k X) := (VaryingDualReduction.dualFamilyReductionHomeomorph k X).bijective
  have hy : Function.Bijective (VaryingDualReduction.dualFamilyReduction k Y) := (VaryingDualReduction.dualFamilyReductionHomeomorph k Y).bijective
  have hn (z : ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X).left) :
      f.left (VaryingDualReduction.dualFamilyReduction k X z) = VaryingDualReduction.dualFamilyReduction k Y (g.left z) :=
    congrArg (fun m => m z) (VaryingDualOpenFactorization.dualFamilyReduction_natural k f)
  constructor
  · intro x y hxy
    obtain ⟨x₀, rfl⟩ := hx.surjective x
    obtain ⟨y₀, rfl⟩ := hx.surjective y
    exact congrArg (VaryingDualReduction.dualFamilyReduction k X)
      (hg.injective (hy.injective ((hn x₀).symm.trans (hxy.trans (hn y₀)))))
  · intro y
    obtain ⟨y₀, rfl⟩ := hy.surjective y
    obtain ⟨x₀, hx₀⟩ := hg.surjective y₀
    exact ⟨VaryingDualReduction.dualFamilyReduction k X x₀, (hn x₀).trans (congrArg (VaryingDualReduction.dualFamilyReduction k Y) hx₀)⟩

theorem dualMorphism_left_isIso_of_openCharts (U : X.left.OpenCover)
    (hU : ∀ i : U.I₀, IsOpenImmersion (U.f i ≫ f.left)) : IsIso f.left := by
  have hb := dualMorphism_bijective_of_reductionIso k f
  have : IsOpenImmersion f.left := IsOpenImmersion.of_openCover_source f.left U hb.injective hU
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top f.left
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr hb.surjective

end

section

/-! 若变动族之间的一个实际映射在实际特殊纤维上为同构，
且局部坐标图给出开浸入，就可在原基底上构造一个同构，
其底层映射正是这个映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k] {X Y : Over (Spec (.of (DualNumber k)))} (f : X ⟶ Y)
    (hred : IsIso ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f))
    (U : X.left.OpenCover) (hU : ∀ i : U.I₀, IsOpenImmersion (U.f i ≫ f.left))

def dualIsoOfReducedIsoOpenCharts : X ≅ Y := by
  have : IsIso f.left := @dualMorphism_left_isIso_of_openCharts k inferInstance X Y f hred U hU
  exact Over.isoMk (asIso f.left) f.w

theorem dualIsoOfReducedIsoOpenCharts_hom : (dualIsoOfReducedIsoOpenCharts k f hred U hU).hom = f := by
  apply Over.OverMorphism.ext
  rfl

end

/-! 将两个实际族之间的同构构造特化到目标为乘积族的情形，
保留特殊纤维上的显式同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k))))
    (f : X ⟶ (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X))
    (hred : IsIso ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f))
    (U : X.left.OpenCover) (hU : ∀ i : U.I₀, IsOpenImmersion (U.f i ≫ f.left))

def dualProductIsoWithReducedIso : X ≅
    (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X) :=
  dualIsoOfReducedIsoOpenCharts k (X := X)
    (Y := (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X)) f hred U hU

theorem dualProductIsoWithReducedIso_hom : (dualProductIsoWithReducedIso k X f hred U hU).hom = f :=
  dualIsoOfReducedIsoOpenCharts_hom k (X := X)
    (Y := (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X)) f hred U hU

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.IsoReduced
