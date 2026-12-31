import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.SchemeSplitting
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 局部平展下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleDescentLocal.EtaleDescent

noncomputable section

/-! 沿所构造的平展覆盖对实际态射和同构作有效下降。
相容性由实际核对（自纤维积）上的相等性表达，
无须引入未加说明的下降谓词。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

variable {S S' : Scheme} (u : S' ⟶ S)
  [Flat u] [Surjective u] [LocallyOfFinitePresentation u]
  {X Y : Over S}

/-- 在局部态射之后忘掉目标的局部基变换。 -/
def localUnderlyingMap (h : (Over.pullback u).obj X ⟶ (Over.pullback u).obj Y) :
    (pullback X.hom u) ⟶ Y.left :=
  h.left ≫ pullback.fst Y.hom u

def Compatible (h : (Over.pullback u).obj X ⟶ (Over.pullback u).obj Y) : Prop :=
  pullback.fst (pullback.fst X.hom u) (pullback.fst X.hom u) ≫ localUnderlyingMap u h =
    pullback.snd (pullback.fst X.hom u) (pullback.fst X.hom u) ≫ localUnderlyingMap u h

/-- 在交叠处相容的局部态射唯一下降为
原基概形上的态射。 -/
theorem exists_unique_morphism
    (h : (Over.pullback u).obj X ⟶ (Over.pullback u).obj Y) (hc : Compatible u h) :
    ∃! q : X ⟶ Y, (Over.pullback u).map q = h := by
  let π := pullback.fst X.hom u
  have hcoeq : ∀ {W : Scheme} (a b : W ⟶ pullback X.hom u), a ≫ π = b ≫ π →
      a ≫ localUnderlyingMap u h = b ≫ localUnderlyingMap u h := by
    intro W a b hab
    let l := pullback.lift a b hab
    have hl := congrArg (fun k => l ≫ k) hc
    simpa only [Compatible, localUnderlyingMap, l, π, Category.assoc,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc] using hl
  let q := EffectiveEpi.desc π (localUnderlyingMap u h) hcoeq
  have hq : π ≫ q = localUnderlyingMap u h := EffectiveEpi.fac _ _ _
  have hbase : q ≫ Y.hom = X.hom := by
    apply (cancel_epi π).mp
    rw [← Category.assoc, hq]
    change (h.left ≫ pullback.fst Y.hom u) ≫ Y.hom = pullback.fst X.hom u ≫ X.hom
    rw [Category.assoc, pullback.condition]
    have hw : h.left ≫ pullback.snd Y.hom u = pullback.snd X.hom u := h.w
    rw [← Category.assoc, hw, pullback.condition]
  let q' : X ⟶ Y := Over.homMk q hbase
  have hmap : (Over.pullback u).map q' = h := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hq
    · exact (pullback.lift_snd _ _ _).trans h.w.symm
  refine ⟨q', hmap, ?_⟩
  intro r hr
  exact (Over.pullback u).map_injective (hr.trans hmap.symm)

/-- 相容的局部同构能够有效下降。将逆映射作为实际态射
作下降，再利用拉回的忠实性证明
左右两条互逆等式。 -/
theorem exists_unique_iso
    (e : (Over.pullback u).obj X ≅ (Over.pullback u).obj Y)
    (hh : Compatible u e.hom) (hi : Compatible u e.inv) :
    ∃! q : X ≅ Y, (Over.pullback u).mapIso q = e := by
  obtain ⟨f, hf, _⟩ := exists_unique_morphism u e.hom hh
  obtain ⟨g, hg, _⟩ := exists_unique_morphism u e.inv hi
  have hfg : f ≫ g = 𝟙 X := by
    apply (Over.pullback u).map_injective
    rw [(Over.pullback u).map_comp, hf, hg, (Over.pullback u).map_id, e.hom_inv_id]
  have hgf : g ≫ f = 𝟙 Y := by
    apply (Over.pullback u).map_injective
    rw [(Over.pullback u).map_comp, hg, hf, (Over.pullback u).map_id, e.inv_hom_id]
  let q : X ≅ Y := ⟨f, g, hfg, hgf⟩
  refine ⟨q, Iso.ext hf, ?_⟩
  intro r hr
  apply Iso.ext
  apply (Over.pullback u).map_injective
  exact (congrArg Iso.hom hr).trans hf.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleDescentLocal.EtaleDescent
