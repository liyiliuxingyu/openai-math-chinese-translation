/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TopCatSheafRestrict.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.Sheaves.Flasque
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 拓扑空间上层的限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite
universe u v w
open _root_.Topology
variable (C : Type v) [Category.{w} C] {X Y : TopCat.{u}} {f : Y ⟶ X}
  (hf : IsOpenEmbedding f)

/-- 沿开嵌入的层的限制。 -/
abbrev restrict : TopCat.Sheaf C X ⥤ TopCat.Sheaf C Y :=
  haveI := hf.functor_isContinuous
  hf.functor.sheafPushforwardContinuous C ..

/-- 沿开嵌入的限制左伴随于推前。 -/
abbrev restrictPushforwardAdjunction : restrict C hf ⊣ TopCat.Sheaf.pushforward C f :=
  haveI := hf.functor_isContinuous
  Adjunction.sheafPushforwardContinuous hf.isOpenMap.adjunction ..

instance restrict_isLeftAdjoint : (restrict C hf).IsLeftAdjoint :=
  (restrictPushforwardAdjunction C hf).isLeftAdjoint

variable (F : TopCat.Sheaf C X) (U V : Opens X)

/-- 从一个层到该层在开集上的限制的推前的伴随单位。 -/
abbrev toRestrict := (restrictPushforwardAdjunction C U.isOpenEmbedding).unit

lemma toRestrict_obj_obj_obj :
    ((restrict C U.isOpenEmbedding ⋙ TopCat.Sheaf.pushforward C U.inclusion').obj F).obj.obj (op V) =
      F.obj.obj (op (U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V))) := rfl

lemma toRestrict_app_hom_app :
    ((toRestrict C U).app F).hom.app (op V) =
      F.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op := by
  let := U.isOpenEmbedding.functor_isContinuous
  exact Adjunction.sheafPushforwardContinuous_unit_app_hom_app
    U.isOpenEmbedding.isOpenMap.adjunction _ _ F (op V)

lemma restrict_comp_sheafToPresheaf_preservesFiniteLimits
    {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f) :
    PreservesFiniteLimits
      (restrict AddCommGrpCat.{u} hf ⋙
        sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) := by
  let := hf.functor_isContinuous
  let : PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := inferInstance
  let : PreservesFiniteLimits
      ((Functor.whiskeringLeft (Opens Y)ᵒᵖ (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj
        hf.functor.op) := inferInstance
  change PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft _ _ _).obj hf.functor.op)
  exact comp_preservesFiniteLimits _ _

lemma sheafToPresheaf_reflectsFiniteShape
    {Y : TopCat.{u}} (J : Type) [SmallCategory J] [FinCategory J] :
    ReflectsLimitsOfShape J
      (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) := by
  infer_instance

/-- 阿贝尔群层沿开嵌入的限制保持有限极限。 -/
instance restrict_preservesFiniteLimits
    {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f) :
    PreservesFiniteLimits (restrict AddCommGrpCat.{u} hf) := by
  let := restrict_comp_sheafToPresheaf_preservesFiniteLimits hf
  constructor
  intro J _ _
  have hPreserve : PreservesLimitsOfShape J
      (restrict AddCommGrpCat.{u} hf ⋙
        sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) := inferInstance
  have hReflect := sheafToPresheaf_reflectsFiniteShape (Y := Y) J
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _
    (restrict AddCommGrpCat.{u} hf)
    (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    hPreserve hReflect

/-- 阿贝尔群层的限制具有可加性。 -/
instance restrict_additive {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f) :
    (restrict AddCommGrpCat.{u} hf).Additive where
  map_add := by
    intros
    apply CategoryTheory.Sheaf.hom_ext
    rfl

/-- 阿贝尔群层的推前具有可加性。 -/
instance pushforward_additive {X Y : TopCat.{u}} (f : Y ⟶ X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add := by
    intros
    apply CategoryTheory.Sheaf.hom_ext
    rfl

/-- 松层限制到开子空间上仍是松层。 -/
theorem flasque_of_restrict {X Y : TopCat.{u}} {f : Y ⟶ X}
    (F : TopCat.Sheaf C X) [F.IsFlasque] (hf : IsOpenEmbedding f) :
    ((restrict C hf).obj F).IsFlasque where
  epi i := by
    change Epi (F.obj.map (hf.functor.op.map i))
    infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech
