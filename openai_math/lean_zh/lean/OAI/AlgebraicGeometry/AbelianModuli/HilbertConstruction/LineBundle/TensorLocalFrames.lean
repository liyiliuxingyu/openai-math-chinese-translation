import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.Frames
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积的局部标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorLocalFrames

noncomputable section

/-! 在线丛带有标架的开集上，模与该线丛的张量积同构于原来的模。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def tensorModuleRightFrameIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (L : Line.Bundles.LineBundle Y)
    (e : (Scheme.Modules.pullback f).obj L.sheaf ≅ Line.Bundles.structureModule X) :
    (Tensor.ProductSheaf.tensorModule M L.sheaf).restrict f ≅ M.restrict f :=
  Tensor.ProductBaseChange.tensorModuleRestrictIso f M L.sheaf ≪≫
    Tensor.ProductSheaf.tensorModuleCongr (Iso.refl _) ((Scheme.Modules.restrictFunctorIsoPullback f).app L.sheaf ≪≫ e) ≪≫
      Tensor.ProductSheaf.tensorModuleCommIso _ _ ≪≫ Tensor.ProductSheaf.tensorModuleUnitLeftIso _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorLocalFrames
