import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.SummandIntertwining
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 通过比较映射转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.ComparisonTransport

noncomputable section

/-! 借助两个交织作用的比较映射，将与自同态相容的拉回同构转移回原来的层。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {X : Scheme.{u}} (F : X.Modules ⥤ X.Modules) {M P : X.Modules}

def sheafComparisonTransport (e : M ≅ P) (d : F.obj P ≅ P) : F.obj M ≅ M :=
  F.mapIso e ≪≫ d ≪≫ e.symm

theorem sheafComparisonTransport_intertwines (e : M ≅ P) (d : F.obj P ≅ P)
    (p : End M) (q : End P) (he : p ≫ e.hom = e.hom ≫ q)
    (hd : F.map q ≫ d.hom = d.hom ≫ q) :
    F.map p ≫ (sheafComparisonTransport F e d).hom =
      (sheafComparisonTransport F e d).hom ≫ p := by
  have hF : F.map p ≫ F.map e.hom = F.map e.hom ≫ F.map q := by
    rw [← F.map_comp, ← F.map_comp, he]
  calc
    F.map p ≫ (sheafComparisonTransport F e d).hom =
        (F.map p ≫ F.map e.hom) ≫ d.hom ≫ e.inv := by
      simp only [sheafComparisonTransport, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Category.assoc]
    _ = (F.map e.hom ≫ F.map q) ≫ d.hom ≫ e.inv :=
      congrArg (fun z => z ≫ d.hom ≫ e.inv) hF
    _ = F.map e.hom ≫ d.hom ≫ q ≫ e.inv := by
      simpa only [Category.assoc] using congrArg (fun z => F.map e.hom ≫ z ≫ e.inv) hd
    _ = F.map e.hom ≫ d.hom ≫ e.inv ≫ p := by
      rw [SummandIntertwining.sheafProjector_intertwining_inverse p q e he]
    _ = (sheafComparisonTransport F e d).hom ≫ p := by
      simp only [sheafComparisonTransport, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Category.assoc]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.ComparisonTransport
