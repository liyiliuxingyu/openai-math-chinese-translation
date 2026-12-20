import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Scheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 常值概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ConstantScheme

noncomputable section

/-! 任意基底上以有限集为标号集的常值概形的有限性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits

universe u

variable {S : Scheme.{u}} {I : Type u}

@[simp]
theorem constantScheme_hom_ι_apply (i : I) (x : S) :
    (ConstantScheme.Iff.constantScheme S I).hom (Sigma.ι (fun _ : I => S) i x) = x :=
  congrArg (fun f : S ⟶ S => f x) (ConstantScheme.Iff.constantScheme_ι_hom i)

/-- 有限个恒等映射的不交并是拓扑闭映射。 -/
theorem constantScheme_isClosedMap [Finite I] : IsClosedMap (ConstantScheme.Iff.constantScheme S I).hom := by
  intro C hC
  have heq : (ConstantScheme.Iff.constantScheme S I).hom '' C =
      ⋃ i : I, (Sigma.ι (fun _ : I => S) i) ⁻¹' C := by
    ext s
    constructor
    · rintro ⟨x, hx, hs⟩
      obtain ⟨⟨i, t⟩, rfl⟩ := (sigmaMk (fun _ : I => S)).surjective x
      rw [sigmaMk_mk, constantScheme_hom_ι_apply] at hs
      subst t
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change Sigma.ι (fun _ : I => S) i s ∈ C
      rw [sigmaMk_mk] at hx
      exact hx
    · intro hs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
      exact ⟨Sigma.ι (fun _ : I => S) i s, hi, constantScheme_hom_ι_apply i s⟩
  rw [heq]
  exact isClosed_iUnion_of_finite (fun i => hC.preimage (Sigma.ι (fun _ : I => S) i).continuous)

/-- 有限常值概形在其基底上是仿射的，即使基底本身并非仿射概形。 -/
instance constantScheme_affineHom [Finite I] : IsAffineHom (ConstantScheme.Iff.constantScheme S I).hom := by
  constructor
  intro U hU
  have : IsAffine U.toScheme := hU
  have : IsAffine (ConstantScheme.Iff.constantScheme U.toScheme I).left :=
    inferInstanceAs (IsAffine (∐ fun _ : I => U.toScheme))
  let e : (ConstantScheme.Iff.constantScheme U.toScheme I).left ≅
      ((ConstantScheme.Iff.constantScheme S I).hom ⁻¹ᵁ U).toScheme :=
    ((Over.forget U.toScheme).mapIso (Constant.BaseChange.constantSchemeBaseChangeIso U.ι I)) ≪≫
      pullbackRestrictIsoRestrict (ConstantScheme.Iff.constantScheme S I).hom U
  exact IsAffine.of_isIso e.inv

/-- 有限常值概形的结构态射在每次基变换后仍是拓扑闭映射。 -/
instance constantScheme_universallyClosed [Finite I] :
    UniversallyClosed (ConstantScheme.Iff.constantScheme S I).hom where
  universally_isClosedMap {X Y} i₁ i₂ f h := by
    let e := Constant.BaseChange.constantSchemeBaseChangeIso i₂ I
    have hsnd : IsClosedMap (pullback.snd (ConstantScheme.Iff.constantScheme S I).hom i₂) := by
      have he : e.inv.left ≫ (ConstantScheme.Iff.constantScheme Y I).hom =
          pullback.snd (ConstantScheme.Iff.constantScheme S I).hom i₂ := e.inv.w
      exact he ▸ (constantScheme_isClosedMap (S := Y) (I := I)).comp
        (((Over.forget Y).mapIso e).inv.homeomorph.isClosedMap)
    have he : h.flip.isoPullback.hom ≫ pullback.snd (ConstantScheme.Iff.constantScheme S I).hom i₂ = f :=
      h.flip.isoPullback_hom_snd
    exact he ▸ hsnd.comp h.flip.isoPullback.hom.homeomorph.isClosedMap

/-- 以有限集为标号集的常值概形在基底上是固有的。 -/
instance constantScheme_proper [Finite I] : IsProper (ConstantScheme.Iff.constantScheme S I).hom where

/-- 以有限集为标号集的常值概形在基底上是有限的。 -/
instance constantScheme_finite [Finite I] : IsFinite (ConstantScheme.Iff.constantScheme S I).hom :=
  IsFinite.of_isProper_of_locallyQuasiFinite _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ConstantScheme
