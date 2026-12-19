import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.OverlapRings
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 交集上的映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.OverlapMaps

noncomputable section

/-! 将齐次坐标乘以同一单位后，实际的射影坐标图映射在交集上一致。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {T : Scheme.{u}} {n : ℕ}

/-- 取值可逆的齐次分母定义了一个经过相应标准开集的态射。 -/
def projectiveFractionMap (c : R →+* Γ(T, ⊤)) (v : Fin (n + 1) → Γ(T, ⊤))
    (f : Projective.ProjectivePresentations.coordinateRing R n) (hf : IsUnit (MvPolynomial.eval₂Hom c v f))
    (d : ℕ) (hfd : f ∈ Projective.ProjectivePresentations.coordinateGrading R n d) (hd : 0 < d) :
    T ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Homogeneous.Fractions.homogeneousFractionEvaluation c v f hf)) ≫
    Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) f hfd hd

/-- 乘上分母而转到交集时，到射影空间的态射保持不变。 -/
theorem projectiveFractionMap_awayMap (c : R →+* Γ(T, ⊤)) (v : Fin (n + 1) → Γ(T, ⊤))
    (f g x : Projective.ProjectivePresentations.coordinateRing R n) (d e : ℕ)
    (hfd : f ∈ Projective.ProjectivePresentations.coordinateGrading R n d) (hge : g ∈ Projective.ProjectivePresentations.coordinateGrading R n e)
    (hd : 0 < d) (hx : x = f * g)
    (hf : IsUnit (MvPolynomial.eval₂Hom c v f)) (hxu : IsUnit (MvPolynomial.eval₂Hom c v x)) :
    projectiveFractionMap c v f hf d hfd hd =
      projectiveFractionMap c v x hxu (d + e) (hx ▸ SetLike.mul_mem_graded hfd hge)
        (hd.trans_le (d.le_add_right e)) := by
  let b := HomogeneousLocalization.awayMap (Projective.ProjectivePresentations.coordinateGrading R n) hge hx
  have hb : (Homogeneous.Fractions.homogeneousFractionEvaluation c v x hxu).comp b = Homogeneous.Fractions.homogeneousFractionEvaluation c v f hf :=
    OverlapRings.homogeneousFractionEvaluation_awayMap c v f g x e hge hx hf hxu
  have ha := Proj.SpecMap_awayMap_awayι (𝒜 := Projective.ProjectivePresentations.coordinateGrading R n) hfd hd hge hx
  change T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Homogeneous.Fractions.homogeneousFractionEvaluation c v f hf)) ≫
    Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) f hfd hd = _
  calc
    _ = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((Homogeneous.Fractions.homogeneousFractionEvaluation c v x hxu).comp b)) ≫
        Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) f hfd hd :=
      congrArg (fun a => T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a) ≫
        Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) f hfd hd) hb.symm
    _ = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Homogeneous.Fractions.homogeneousFractionEvaluation c v x hxu)) ≫
        (Spec.map (CommRingCat.ofHom b) ≫ Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) f hfd hd) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    _ = _ := congrArg (fun a =>
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Homogeneous.Fractions.homogeneousFractionEvaluation c v x hxu)) ≫ a) ha

/-- 归一化的坐标图映射就是相应的齐次分式映射。 -/
theorem projectiveChartMap_eq_fraction (c : R →+* Γ(T, ⊤)) (v : Fin (n + 1) → Γ(T, ⊤))
    (i : Fin (n + 1)) (hi : v i = 1)
    (hf : IsUnit (MvPolynomial.eval₂Hom c v (MvPolynomial.X i))) :
    ProjectiveChart.Evaluation.projectiveChartMap c v i hi = projectiveFractionMap c v (MvPolynomial.X i) hf 1
      (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one :=
  congrArg (fun a => T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a) ≫
      Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one)
    (Homogeneous.Fractions.projectiveChartEvaluation_eq_fraction c v i hi hf)

/-- 用单位改变归一化坐标，不改变到射影空间的实际态射。 -/
theorem projectiveChartMap_normalize (c : R →+* Γ(T, ⊤)) (v : Fin (n + 1) → Γ(T, ⊤))
    (i j : Fin (n + 1)) (hi : v i = 1) (a : Γ(T, ⊤)ˣ) (hj : v j = a) :
    ProjectiveChart.Evaluation.projectiveChartMap c v i hi =
      ProjectiveChart.Evaluation.projectiveChartMap c (fun k => (↑a⁻¹ : Γ(T, ⊤)) * v k) j (OverlapRings.normalizedCoordinate_eq_one v j a hj) := by
  let xi : Projective.ProjectivePresentations.coordinateRing R n := MvPolynomial.X i
  let xj : Projective.ProjectivePresentations.coordinateRing R n := MvPolynomial.X j
  have hui : IsUnit (MvPolynomial.eval₂Hom c v xi) :=
    ((MvPolynomial.eval₂Hom_X' c v i).trans hi).symm ▸ isUnit_one
  have huj : IsUnit (MvPolynomial.eval₂Hom c v xj) :=
    ((MvPolynomial.eval₂Hom_X' c v j).trans hj).symm ▸ a.isUnit
  have hprod : IsUnit (MvPolynomial.eval₂Hom c v (xi * xj)) :=
    (map_mul (MvPolynomial.eval₂Hom c v) xi xj).symm ▸ hui.mul huj
  have hiMap := projectiveFractionMap_awayMap c v xi xj (xi * xj) 1 1
    (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j)
    Nat.zero_lt_one rfl hui hprod
  have hjMap := projectiveFractionMap_awayMap c v xj xi (xi * xj) 1 1
    (MvPolynomial.isHomogeneous_X R j) (MvPolynomial.isHomogeneous_X R i)
    Nat.zero_lt_one (mul_comm xi xj) huj hprod
  have hn : projectiveFractionMap c v xj huj 1 (MvPolynomial.isHomogeneous_X R j) Nat.zero_lt_one =
      ProjectiveChart.Evaluation.projectiveChartMap c (fun k => (↑a⁻¹ : Γ(T, ⊤)) * v k) j (OverlapRings.normalizedCoordinate_eq_one v j a hj) :=
    congrArg (fun b => T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom b) ≫
      Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) xj (MvPolynomial.isHomogeneous_X R j) Nat.zero_lt_one)
      (OverlapRings.homogeneousFractionEvaluation_normalized c v j a hj huj)
  exact (projectiveChartMap_eq_fraction c v i hi hui).trans (hiMap.trans (hjMap.symm.trans hn))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.OverlapMaps
