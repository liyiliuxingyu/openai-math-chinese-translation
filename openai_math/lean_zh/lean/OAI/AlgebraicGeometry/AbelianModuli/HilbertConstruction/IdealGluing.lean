import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 理想的粘合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 局部有向开覆盖上的相容理想层的有效粘合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {C : X.OpenCover} [Category C.I₀] [C.LocallyDirected]
variable [Small.{u} C.I₀] [Quiver.IsThin C.I₀] (D : IdealDescent.IdealDescentData C)

/-- 粘合各局部闭子概形后得到到环境概形的闭浸入。 -/
theorem IdealDescent.IdealDescentData.glued_closedImmersion : IsClosedImmersion D.relativeGluingData.toBase := by
  apply IsZariskiLocalAtTarget.of_openCover C
  intro i
  let h := (D.relativeGluingData.isPullback_natTrans_ι_toBase i).flip
  have he : C.pullbackHom D.relativeGluingData.toBase i =
      h.isoPullback.inv ≫ (D.ideal i).subschemeι := h.isoPullback_inv_snd.symm
  rw [he]
  exact @IsClosedImmersion.comp _ _ _ h.isoPullback.inv (D.ideal i).subschemeι
    inferInstance (inferInstanceAs (IsClosedImmersion (D.ideal i).subschemeι))

/-- 粘合所得闭子概形的具体定义理想。 -/
def IdealDescent.IdealDescentData.gluedIdeal : X.IdealSheafData := D.relativeGluingData.toBase.ker

/-- 粘合后的理想在每张坐标图上的限制恰为给定的局部理想。 -/
theorem IdealDescent.IdealDescentData.gluedIdeal_comap (i : C.I₀) : (D.gluedIdeal).comap (C.f i) = D.ideal i := by
  have : IsClosedImmersion D.relativeGluingData.toBase := D.glued_closedImmersion
  let h := D.relativeGluingData.isPullback_natTrans_ι_toBase i
  have he : (D.ideal i).subschemeι.ker = D.gluedIdeal.comap (C.f i) :=
    (congrArg Scheme.Hom.ker h.isoPullback_hom_fst).symm.trans
      ((Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom _).trans
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion D.relativeGluingData.toBase (C.f i)))
  exact he.symm.trans (D.ideal i).ker_subschemeι

/-- 相容的局部理想可粘合成唯一的整体拟凝聚理想层。 -/
theorem IdealDescent.IdealDescentData.existsUnique_ideal : ∃! I : X.IdealSheafData, ∀ i, I.comap (C.f i) = D.ideal i := by
  refine ⟨D.gluedIdeal, D.gluedIdeal_comap, ?_⟩
  intro I hI
  exact ClosedFamily.OpenEquality.ideal_eq_of_open_cover C I D.gluedIdeal
    (fun i => (hI i).trans (D.gluedIdeal_comap i).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
