import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import Mathlib.RingTheory.RingHom.StandardSmooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 域上仿射坐标片的维数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldAffineChartDimension

noncomputable section

/-! 域上相对维数为 g 的光滑态射在每一点都有一个具体的仿射坐标片，其坐标代数是该域上维数为 g 的标准光滑代数。基域的系数映射采用仿射谱与整体函数之间的典范同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem smoothField_exists_affine_chart_dimension
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (g : ℕ) [SmoothOfRelativeDimension g p] (x : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V),
      RingHom.IsStandardSmoothOfRelativeDimension g
        ((p.appTop ≫ X.presheaf.map V.leTop.op).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
  obtain ⟨U, _, V, hV, hx, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := g) (f := p) x
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    have hy : p x = y := Subsingleton.elim _ _
    exact hy ▸ e hx
  subst U
  have hzero : (Scheme.ΓSpecIso (.of K)).inv.hom.IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  refine ⟨V, hV, hx, ?_⟩
  have happ : p.appLE ⊤ V e = p.appTop ≫ X.presheaf.map V.leTop.op := rfl
  simpa only [Nat.add_zero, happ] using hstd.comp hzero

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldAffineChartDimension
