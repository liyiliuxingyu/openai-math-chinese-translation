import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PoincareCechData
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.RigidifiedLineObjectDescent
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.LineOpenLocality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 庞加莱线丛对象 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PoincareLineObject.DirectedPolarizedSchemeGluing

noncomputable section

/-! 在两个已粘合的阿贝尔概形上实际构造出的全局庞加莱线丛。
它是齐次的，在阿贝尔因子的零截面处已规范化，
且沿各坐标图自身的映射恢复原有的庞加莱线丛。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open OAI.AlgebraicGeometry.Isogenies.NeighborCounting.PoincareNormalization

variable {S : Scheme.{0}} [IsLocallyNoetherian S] (C : S.OpenCover.{0})
  [Category C.I₀] [C.LocallyDirected] [Small.{0} C.I₀] [Quiver.IsThin C.I₀]
  [∀ i, IsLocallyNoetherian (C.X i)] {g N : ℕ} {δ : Fin g → ℕ}
  (F : ∀ i, PolarizationData.PolarizedAbelianWithFullLevel g δ N (C.X i)) (hN : 3 ≤ N)
  (e : ∀ {i j : C.I₀} (f : i ⟶ j), Moduli.Isomorphisms.LevelPreservingIso (F i) ((F j).pullback (C.trans f)))

local notation "A" => OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PolarizedSchemeGluing.DirectedPolarizedSchemeGluing.abelian C F hN e
local notation "E" => OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes.AbelianScheme.scheme (OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PolarizedSchemeGluing.DirectedPolarizedSchemeGluing.dualAbelian C F hN e)
local notation "V" => OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PoincareCechData.DirectedPolarizedSchemeGluing.poincareCover C F hN e
local notation "D" => OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PoincareCechData.DirectedPolarizedSchemeGluing.poincareLineData C F hN e

/-- 这是一个实际的秩一局部自由层，由原生的开覆盖对象下降
及全局零截面规范化得到。 -/
def poincareLine : Line.Bundles.LineBundle (E ⊗ (A).scheme).left := (D).normalizedLineObject

def poincareLineZero :
    ((poincareLine C F hN e).pullback (Isogenies.NeighborCounting.PoincareNormalization.familyZero A E).left).sheaf ≅ Line.Bundles.structureModule (E).left :=
  (D).normalizedLineObject_zero

theorem poincareLine_homogeneous :
    (A).IsHomogeneousPicardClass E (Line.Bundles.LineBundle.classOf (poincareLine C F hN e)) := by
  apply Homogeneous.LineOpenLocality.homogeneous_of_parameter_openCover A (poincareLine C F hN e) V
  intro i
  have hi : (A).IsHomogeneousPicardClass (Embedded.FamilyOpenCover.overOpenCoverObject E V i)
      (Line.Bundles.LineBundle.classOf ((D).line i).lineBundle) :=
    (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincare_homogeneous C F hN e i).pullback A (PoincareCechData.DirectedPolarizedSchemeGluing.poincareCoverParameterIso C F hN e i).hom
  exact (congrArg ((A).IsHomogeneousPicardClass (Embedded.FamilyOpenCover.overOpenCoverObject E V i))
    ((D).normalizedLineObject_recovery_class i)).mpr hi

omit [IsLocallyNoetherian S] in
theorem poincareCoverParameterIso_inclusion (i : C.I₀) :
    (PoincareCechData.DirectedPolarizedSchemeGluing.poincareCoverParameterIso C F hN e i).hom ≫ PoincareTransitions.DirectedPolarizedSchemeGluing.poincareParameterInclusion C F hN e i =
      Embedded.FamilyOpenCover.overOpenCoverMap E V i := by
  apply Over.OverMorphism.ext
  exact Category.id_comp _

/-- 以原坐标图的对偶为参数作恢复，无须借助
辅助覆盖对象的结构映射。 -/
theorem poincareLine_recovery_class (i : C.I₀) :
    Line.Bundles.LineBundle.pullbackClass (PoincareTransitions.DirectedPolarizedSchemeGluing.poincareParameterInclusion C F hN e i ▷ (A).scheme).left
      (Line.Bundles.LineBundle.classOf (poincareLine C F hN e)) =
      Line.Bundles.LineBundle.classOf (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincare C F hN e i) := by
  let b := PoincareCechData.DirectedPolarizedSchemeGluing.poincareCoverParameterIso C F hN e i
  let q := PoincareTransitions.DirectedPolarizedSchemeGluing.poincareParameterInclusion C F hN e i
  let c := (Over.forget S).mapIso (whiskerRightIso b (A).scheme)
  have h : c.hom ≫ (q ▷ (A).scheme).left = (Embedded.FamilyOpenCover.overOpenCoverMap E V i ▷ (A).scheme).left :=
    congrArg Over.Hom.left ((comp_whiskerRight b.hom q (A).scheme).symm.trans
      (congrArg (fun f => f ▷ (A).scheme) (poincareCoverParameterIso_inclusion C F hN e i)))
  apply (Line.Bundles.LineBundle.pullbackIso c).injective
  change Line.Bundles.LineBundle.pullbackClass c.hom
      (Line.Bundles.LineBundle.pullbackClass (q ▷ (A).scheme).left (Line.Bundles.LineBundle.classOf (poincareLine C F hN e))) =
    Line.Bundles.LineBundle.pullbackClass c.hom (Line.Bundles.LineBundle.classOf (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincare C F hN e i))
  exact (Line.Bundles.LineBundle.pullbackClass_comp c.hom (q ▷ (A).scheme).left _).symm.trans
    ((congrArg (fun f => Line.Bundles.LineBundle.pullbackClass f (Line.Bundles.LineBundle.classOf (poincareLine C F hN e))) h).trans
      ((D).normalizedLineObject_recovery_class i))

def poincareLineOriginalMap (i : C.I₀) :
    ((F i).dual.abelian.scheme ⊗ (F i).abelian.scheme).left ⟶ (E ⊗ (A).scheme).left :=
  (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincareComparison C F hN e i).hom ≫
    (PoincareTransitions.DirectedPolarizedSchemeGluing.poincareParameterInclusion C F hN e i ▷ (A).scheme).left

/-- 沿实际的混合乘积映射，在线丛类群中
精确恢复原有的局部庞加莱层。 -/
theorem poincareLine_originalRecovery (i : C.I₀) :
    Line.Bundles.LineBundle.pullbackClass (poincareLineOriginalMap C F hN e i)
      (Line.Bundles.LineBundle.classOf (poincareLine C F hN e)) = Line.Bundles.LineBundle.classOf (F i).dual.poincare :=
  (Line.Bundles.LineBundle.pullbackClass_comp (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincareComparison C F hN e i).hom
    (PoincareTransitions.DirectedPolarizedSchemeGluing.poincareParameterInclusion C F hN e i ▷ (A).scheme).left _).trans
      ((congrArg (Line.Bundles.LineBundle.pullbackClass (PoincareTransitions.DirectedPolarizedSchemeGluing.localPoincareComparison C F hN e i).hom)
        (poincareLine_recovery_class C F hN e i)).trans
          (ReferenceFamily.PoincareFixedComparison.fixedFamilyPoincare_recovery_class (F i).dual A (C.f i) (PolarizedSchemeGluing.DirectedPolarizedSchemeGluing.abelianChartIso C F hN e i)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.PoincareLineObject.DirectedPolarizedSchemeGluing
