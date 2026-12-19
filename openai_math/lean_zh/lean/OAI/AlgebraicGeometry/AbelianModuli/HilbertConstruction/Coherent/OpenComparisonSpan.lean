import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coherent.ModulePullbacks
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 开集上比较用的两个同源态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coherent.OpenComparisonSpan

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
universe u

/-- 比较对象取为一个限制层的拟凝聚正像中
实际构造的纤维积。两个态射在指定的开集上都成为同构，
并在该开集上实现给定的比较。 -/
theorem exists_coherent_comparison_span
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) [QuasiCompact U.ι]
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    [M.IsFiniteType] [N.IsFiniteType]
    (e : M.restrict U.ι ≅ N.restrict U.ι) :
    ∃ (K : X.Modules) (a : K ⟶ M) (b : K ⟶ N),
      K.IsQuasicoherent ∧ K.IsFiniteType ∧
      IsIso ((restrictFunctor U.ι).map a) ∧
      IsIso ((restrictFunctor U.ι).map b) ∧
      (restrictFunctor U.ι).map a ≫ e.hom = (restrictFunctor U.ι).map b := by
  let F := restrictFunctor U.ι
  let G := pushforward U.ι
  let adj := restrictAdjunction U.ι
  let Q := G.obj (F.obj N)
  let a : M ⟶ Q := adj.unit.app M ≫ G.map e.hom
  let b : N ⟶ Q := adj.unit.app N
  have : Q.IsQuasicoherent :=
    Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent U.ι (F.obj N)
  have ha : IsIso (F.map a) := by
    dsimp only [a]
    rw [F.map_comp]
    infer_instance
  have hb : IsIso (F.map b) := by
    dsimp only [b, F, adj]
    infer_instance
  have : PreservesLimits F := Module.RestrictionLimits.moduleRestrictFunctor_preservesLimits U.ι
  have hsquare := (IsPullback.of_hasPullback a b).map F
  refine ⟨pullback a b, pullback.fst a b, pullback.snd a b,
    ModulePullbacks.modulePullback_quasicoherent a b, ModulePullbacks.modulePullback_finiteType a b,
    hsquare.isIso_fst_of_isIso, hsquare.isIso_snd_of_isIso, ?_⟩
  have ha' : F.map a ≫ adj.counit.app (F.obj N) = e.hom := by
    dsimp only [a]
    rw [F.map_comp, Category.assoc]
    change F.map (adj.unit.app M) ≫ (G ⋙ F).map e.hom ≫
      adj.counit.app (F.obj N) = e.hom
    rw [adj.counit.naturality]
    change F.map (adj.unit.app M) ≫ adj.counit.app (F.obj M) ≫ e.hom = e.hom
    have ht : F.map (adj.unit.app M) ≫ adj.counit.app (F.obj M) = 𝟙 _ :=
      adj.left_triangle_components M
    rw [← Category.assoc, ht, Category.id_comp]
  have hb' : F.map b ≫ adj.counit.app (F.obj N) = 𝟙 _ :=
    adj.left_triangle_components N
  have h := congrArg (fun t => t ≫ adj.counit.app (F.obj N)) hsquare.w
  simpa only [Category.assoc, ha', hb', Category.comp_id] using h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coherent.OpenComparisonSpan
