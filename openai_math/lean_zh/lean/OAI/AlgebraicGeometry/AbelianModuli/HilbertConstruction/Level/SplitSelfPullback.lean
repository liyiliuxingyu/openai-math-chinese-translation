import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.KernelTorsor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Product
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 分裂的自身拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构对应的倍乘态射沿自身作基变换后，所得概形为其源概形的若干副本的不交并，第一投影在每个副本上均为恒等映射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {g n : ℕ} (A : Abelian.Schemes.AbelianScheme g S)

def Abelian.Schemes.AbelianScheme.fullLevelSplitSelfPullbackIso (level : A.FullLevel n) :
    (Level.Scheme.constantFullLevelScheme g n A.scheme.left).left ≅
      Limits.pullback (A.multiplication n).left (A.multiplication n).left :=
  ConstantScheme.Product.constantSchemeProductIso A.scheme (ULift.{u} (Multiplicative (Fin (2 * g) → ZMod n))) ≪≫
    A.fullLevelKernelTorsorSchemeIso level

@[reassoc]
theorem Abelian.Schemes.AbelianScheme.fullLevelSplitSelfPullbackIso_fst (level : A.FullLevel n) :
    (A.fullLevelSplitSelfPullbackIso level).hom ≫
      pullback.fst (A.multiplication n).left (A.multiplication n).left =
        (Level.Scheme.constantFullLevelScheme g n A.scheme.left).hom := by
  change ((ConstantScheme.Product.constantSchemeProductIso A.scheme _).hom ≫ (A.fullLevelKernelTorsorSchemeIso level).hom) ≫ _ = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (ConstantScheme.Product.constantSchemeProductIso A.scheme _).hom ≫ k)
      (A.fullLevelKernelTorsorSchemeIso_fst level)).trans (ConstantScheme.Product.constantSchemeProductIso_fst A.scheme _))

@[reassoc]
theorem Abelian.Schemes.AbelianScheme.fullLevelSplitSelfPullbackIso_label_fst (level : A.FullLevel n)
    (i : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod n))) :
    Sigma.ι (fun _ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod n)) => A.scheme.left) i ≫
      (A.fullLevelSplitSelfPullbackIso level).hom ≫
        pullback.fst (A.multiplication n).left (A.multiplication n).left = 𝟙 A.scheme.left :=
  (congrArg (fun k => Sigma.ι (fun _ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod n)) => A.scheme.left) i ≫ k)
    (A.fullLevelSplitSelfPullbackIso_fst level)).trans (ConstantScheme.Iff.constantScheme_ι_hom i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
