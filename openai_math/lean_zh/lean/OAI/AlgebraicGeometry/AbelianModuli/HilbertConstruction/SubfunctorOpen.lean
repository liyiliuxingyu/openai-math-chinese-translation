import OAI.AlgebraicGeometry.FormalGeometry.Completion.OverSubfunctor
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SubfunctorSchemeGluing
import OAI.AlgebraicGeometry.FormalGeometry.Completion.RepresentedSubfunctorCharts
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.SubfunctorRepresentations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompositeParameterPoints
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 子函子的开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubfunctorOpen

noncomputable section

/-! 粘合相对子函子的实际单态坐标片轨迹。
属于该子函子这一性质的下降是显式假设。仅有局部可表性
并不能将此前层与粘合所得概形所表示的层等同起来。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

variable {B : Scheme.{u}} {M : Over B}

/-- 属于原有子函子这一性质可从覆盖筛下降。 -/
def SubfunctorZariskiLocalMembership (F : Subfunctor (yoneda.obj M)) : Prop :=
  ∀ (T : Over B) (x : T ⟶ M),
    F.sieveOfSection x ∈ (Scheme.zariskiTopology.over B) T → x ∈ F.obj (.op T)

theorem subfunctor_isSheaf_of_zariskiLocalMembership
    (F : Subfunctor (yoneda.obj M)) (hF : SubfunctorZariskiLocalMembership F) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over B) F.toFunctor := by
  have hM := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.zariskiTopology.over B) (yoneda.obj M)
  apply (F.isSheaf_iff hM).mpr
  intro T x hx
  exact hF T.unop x hx

/-- 实际的坐标片参数，以及原有的适用于一切测试概形的分解
判据。有关坐标片的假设只涉及所给的局部轨迹。 -/
structure SubfunctorOpenChart (F : Subfunctor (yoneda.obj M))
    {U : Scheme.{u}} (i : U ⟶ M.left) where
  parameter : Over U
  mono : Mono parameter.hom
  locallyFiniteType : LocallyOfFiniteType parameter.hom
  quasiCompact : QuasiCompact parameter.hom
  lifts : ∀ (T : Scheme.{u}) (a : T ⟶ U),
    (a ≫ i) ∈ (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).obj (.op T) ↔
      ∃ z : T ⟶ parameter.left, z ≫ parameter.hom = a

attribute [instance] SubfunctorOpenChart.mono
attribute [instance] SubfunctorOpenChart.locallyFiniteType
attribute [instance] SubfunctorOpenChart.quasiCompact

namespace SubfunctorOpenGluing
variable (F : Subfunctor (yoneda.obj M))
    (hF : SubfunctorZariskiLocalMembership F) (U : M.left.OpenCover.{u})
    (C : ∀ i, SubfunctorOpenChart F (U.f i))

include hF U C in
theorem underlying_isRepresentable : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable :=
  FormalGeometry.Completion.SubfunctorSchemeGluing.Construction.subfunctor_isRepresentable_of_openCover (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F) U
    (fun i => (C i).parameter) (fun i => (C i).lifts)
    (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor_isSheaf F Scheme.zariskiTopology
      (subfunctor_isSheaf_of_zariskiLocalMembership F hF))

/-- 在参数基底上粘合原有坐标片轨迹所得的概形。 -/
def parameter : Over M.left := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  exact FormalGeometry.Completion.RepresentedSubfunctor.Construction.representedSubfunctorFamily (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F)

instance parameter_mono : Mono (SubfunctorOpenGluing.parameter F hF U C).hom := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  exact FormalGeometry.Completion.RepresentedSubfunctor.Construction.representedSubfunctorFamily_mono (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F)

/-- 每个坐标片都由其实际的笛卡尔方块恢复。 -/
def chartMap (i : U.I₀) : (C i).parameter.left ⟶ (SubfunctorOpenGluing.parameter F hF U C).left := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  exact FormalGeometry.Completion.RepresentedSubfunctorCharts.Construction.representedSubfunctorChartMap (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F) (U.f i)
    (C i).parameter.hom (C i).lifts

theorem chart_isPullback (i : U.I₀) :
    IsPullback (chartMap F hF U C i) (C i).parameter.hom (SubfunctorOpenGluing.parameter F hF U C).hom (U.f i) := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  exact FormalGeometry.Completion.RepresentedSubfunctorCharts.Construction.representedSubfunctorChart_isPullback (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F) (U.f i)
    (C i).parameter.hom (C i).lifts

theorem parameter_localProperty (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
    (hQ : ∀ i, Q (C i).parameter.hom) : Q (SubfunctorOpenGluing.parameter F hF U C).hom := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  exact FormalGeometry.Completion.RepresentedSubfunctorCharts.Construction.representedSubfunctor_localProperty (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F) U
    (fun i => (C i).parameter) (fun i => (C i).lifts) Q hQ

instance parameter_locallyOfFiniteType : LocallyOfFiniteType (SubfunctorOpenGluing.parameter F hF U C).hom := by
  let : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  exact parameter_localProperty F hF U C (@LocallyOfFiniteType) (fun i => (C i).locallyFiniteType)

instance parameter_quasiCompact : QuasiCompact (SubfunctorOpenGluing.parameter F hF U C).hom := by
  let : IsZariskiLocalAtTarget (@QuasiCompact.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  exact parameter_localProperty F hF U C (@QuasiCompact) (fun i => (C i).quasiCompact)

instance parameter_locallyNoetherian [IsLocallyNoetherian M.left] :
    IsLocallyNoetherian (SubfunctorOpenGluing.parameter F hF U C).left :=
  LocallyOfFiniteType.isLocallyNoetherian (SubfunctorOpenGluing.parameter F hF U C).hom

instance parameter_compactSpace [CompactSpace M.left] : CompactSpace (SubfunctorOpenGluing.parameter F hF U C).left :=
  QuasiCompact.compactSpace_of_compactSpace (SubfunctorOpenGluing.parameter F hF U C).hom

/-- 保留原有的环境基底。 -/
def parameterOver : Over B := (Over.map M.hom).obj (SubfunctorOpenGluing.parameter F hF U C)

def inclusion : parameterOver F hF U C ⟶ M :=
  CompositeParameterPoints.compositeParameterProjection M (SubfunctorOpenGluing.parameter F hF U C)

instance inclusion_mono : Mono (inclusion F hF U C) := by
  let : Mono (inclusion F hF U C).left := parameter_mono F hF U C
  exact Over.mono_of_mono_left _

instance inclusion_locallyOfFiniteType : LocallyOfFiniteType (inclusion F hF U C).left :=
  parameter_locallyOfFiniteType F hF U C

instance inclusion_quasiCompact : QuasiCompact (inclusion F hF U C).left :=
  parameter_quasiCompact F hF U C

/-- 在每个测试概形上，原有谓词都等价于相应的分解条件。 -/
theorem lifts_iff (T : Over B) (x : T ⟶ M) :
    x ∈ F.obj (.op T) ↔ ∃ z : T ⟶ parameterOver F hF U C, z ≫ inclusion F hF U C = x := by
  let : (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F).toFunctor.IsRepresentable := underlying_isRepresentable F hF U C
  have hp := FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor_mem F x
  have hf := FormalGeometry.Completion.RepresentedSubfunctor.Construction.representedSubfunctor_factorization (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F) T.left x.left
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hf.mp (hp.mpr hx)
    have hw : z ≫ (parameterOver F hF U C).hom = T.hom := by
      change z ≫ ((SubfunctorOpenGluing.parameter F hF U C).hom ≫ M.hom) = T.hom
      exact (Category.assoc z (FormalGeometry.Completion.RepresentedSubfunctor.Construction.representedSubfunctorFamily (FormalGeometry.Completion.OverSubfunctor.Construction.overSubfunctor F)).hom M.hom).symm.trans
        ((congrArg (fun a => a ≫ M.hom) hz).trans x.w)
    exact ⟨Over.homMk z hw, Over.OverMorphism.ext hz⟩
  · rintro ⟨z, hz⟩
    exact hp.mp (hf.mpr ⟨z.left, congrArg Over.Hom.left hz⟩)

theorem represents :
    ∃ e : yoneda.obj (parameterOver F hF U C) ≅ F.toFunctor,
      e.hom ≫ F.ι = yoneda.map (inclusion F hF U C) :=
  HilbertScheme.Presentations.SubfunctorRepresentations.subfunctor_representation_of_lifts F (inclusion F hF U C)
    (lifts_iff F hF U C)

end SubfunctorOpenGluing

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubfunctorOpen
