import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedIsomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 同构的唯一性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
保极化同构的对偶分量由其阿贝尔概形分量决定。
因此，固定一个闭嵌入即可保证嵌入对象的同构唯一。
这里的命题与仅涉及水平结构的刚性定理有别。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}

/-- 保极化同构由它在阿贝尔概形上的映射决定。 -/
theorem Moduli.Isomorphisms.LevelPreservingIso.ext_abelian {A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S}
    (e h : Moduli.Isomorphisms.LevelPreservingIso A B) (he : e.abelian.hom = h.abelian.hom) : e = h := by
  have : Epi ((Over.forget S).map A.polarization.isogeny.hom) :=
    Flat.epi_of_flat_of_surjective A.polarization.isogeny.hom.left
  have : Epi A.polarization.isogeny.hom := Functor.epi_of_epi_map (Over.forget S) inferInstance
  have hd : e.dual.hom = h.dual.hom := (cancel_epi A.polarization.isogeny.hom).mp
    (e.polarization.trans ((congrArg (fun a => a ≫ B.polarization.isogeny.hom) he).trans
      h.polarization.symm))
  have hab : e.abelian = h.abelian := Iso.ext he
  have hdual : e.dual = h.dual := Iso.ext hd
  cases e
  cases h
  cases hab
  cases hdual
  rfl

variable {P : Over S} {T : Over S}

/-- 保持同一组固定闭嵌入的两个同构相同。 -/
instance Embedded.IsomorphismUniqueness.embeddedLevelIso_subsingleton (A B : Embedded.PolarizedObjects.EmbeddedPolarizedObject P g δ N T) :
    Subsingleton (Embedded.PolarizedIsomorphisms.EmbeddedLevelIso A B) where
  allEq e h := by
    have : Mono ((Over.forget T.left).map B.embedding) :=
      inferInstanceAs (Mono B.embedding.left)
    have : Mono B.embedding := Functor.mono_of_mono_map (Over.forget T.left) inferInstance
    have hab : e.iso.abelian.hom = h.iso.abelian.hom :=
      (cancel_mono B.embedding).mp (e.embedding.trans h.embedding.symm)
    have hi := Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e.iso h.iso hab
    cases e
    cases h
    cases hi
    rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
