import OAI.RepresentationTheory.Hecke.NoetherianTargetPELRecovery
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MonoidHomOpenLocality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.IsomorphismUniqueness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 到目标的同构的开局部性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 到一个带模型的目标的局部完整极化比较映射可恢复
一个整体比较映射。阿贝尔部分指定为一个实际的概形
同构，其群运算等式也从该覆盖下降。
源族和测试概形均不受限制。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (f : T ⟶ S)
    (B : PolarizationData.PolarizedAbelianWithFullLevel g δ N T)
    (e : B.abelian.scheme ≅ (A.pullback f).abelian.scheme)
    (C : T.OpenCover)
    (a : ∀ i, Moduli.Isomorphisms.LevelPreservingIso (B.pullback (C.f i)) ((A.pullback f).pullback (C.f i)))
    (ha : ∀ i, (a i).abelian.hom = (Over.pullback (C.f i)).map e.hom)

/-- 只有目标须来自局部 Noether 模型。
特别地，不要求源族或 T 为 Noether 的。 -/
def Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget : Moduli.Isomorphisms.LevelPreservingIso B (A.pullback f) := by
  letI : IsMonHom e.hom := by
    apply MonoidHomOpenLocality.isMonHom_of_openCover e.hom C
    intro i
    rw [← ha i]
    exact (a i).abelianGroup
  exact RepresentationTheory.Hecke.NoetherianTargetPELRecovery.OrdinaryCharacterIntrinsic.polarized_comparison_to_noetherian_pullback_of_local A f B e C a ha

theorem Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget_abelian :
    (Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget A f B e C a ha).abelian = e := rfl

/-- 所恢复的整体比较映射限制后给出每个原有的局部比较映射，
包括它的对偶和 Poincaré 数据。 -/
theorem Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget_pullback (i : C.I₀) :
    (Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget A f B e C a ha).pullback (C.f i) = a i := by
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian
  change (Over.pullback (C.f i)).map e.hom = (a i).abelian.hom
  exact (ha i).symm

theorem Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget_unique (q : Moduli.Isomorphisms.LevelPreservingIso B (A.pullback f))
    (hq : q.abelian = e) : q = Moduli.Isomorphisms.LevelPreservingIso.ofOpenCover_modeledTarget A f B e C a ha :=
  Moduli.Isomorphisms.LevelPreservingIso.ext_abelian q _ (congrArg Iso.hom hq)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
