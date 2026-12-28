import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.BilinearRestriction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量积与换基 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 模层的实际张量积与限制及开浸入下的拉回交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- 张量层的限制余表示以各因子的限制为源的双线性映射函子。 -/
def Bilinear.Sheaves.SheafBilinearMap.restrictedCorepresentable (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (Bilinear.Sheaves.SheafBilinearMap.outputFunctor (M.restrict f) (N.restrict f)).CorepresentableBy
      ((Tensor.ProductSheaf.tensorModule M N).restrict f) where
  homEquiv {P} := ((Scheme.Modules.restrictAdjunction f).homEquiv (Tensor.ProductSheaf.tensorModule M N) P).trans
    ((Bilinear.Sheaves.SheafBilinearMap.tensorHomEquiv M N ((Scheme.Modules.pushforward f).obj P)).trans
      (Bilinear.Sheaves.SheafBilinearMap.restrictHomEquiv f M N P).symm)
  homEquiv_comp {P Q} h a := by
    let eQ := (Bilinear.Sheaves.SheafBilinearMap.restrictHomEquiv f M N Q).symm
    exact (congrArg (fun b => eQ (Bilinear.Sheaves.SheafBilinearMap.tensorHomEquiv M N
      ((Scheme.Modules.pushforward f).obj Q) b))
      ((Scheme.Modules.restrictAdjunction f).homEquiv_naturality_right a h)).trans
        ((congrArg eQ (Bilinear.Sheaves.SheafBilinearMap.tensorHomEquiv_postcomp
          ((Scheme.Modules.restrictAdjunction f).homEquiv (Tensor.ProductSheaf.tensorModule M N) P a)
          ((Scheme.Modules.pushforward f).map h))).trans
            (Bilinear.Sheaves.SheafBilinearMap.restrictHomEquiv_symm_postcomp f M N
              (Bilinear.Sheaves.SheafBilinearMap.tensorHomEquiv M N ((Scheme.Modules.pushforward f).obj P)
                ((Scheme.Modules.restrictAdjunction f).homEquiv (Tensor.ProductSheaf.tensorModule M N) P a)) h))

/-- 限制与模层的张量积交换。 -/
def Tensor.ProductBaseChange.tensorModuleRestrictIso (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (Tensor.ProductSheaf.tensorModule M N).restrict f ≅ Tensor.ProductSheaf.tensorModule (M.restrict f) (N.restrict f) :=
  (Bilinear.Sheaves.SheafBilinearMap.restrictedCorepresentable f M N).uniqueUpToIso
    (Bilinear.Sheaves.SheafBilinearMap.corepresentable (M.restrict f) (N.restrict f))

/-- 沿开浸入的典范模层拉回与张量积交换。 -/
def Tensor.ProductBaseChange.tensorModulePullbackIso (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (Tensor.ProductSheaf.tensorModule M N) ≅
      Tensor.ProductSheaf.tensorModule ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) :=
  ((Scheme.Modules.restrictFunctorIsoPullback f).app (Tensor.ProductSheaf.tensorModule M N)).symm ≪≫
    Tensor.ProductBaseChange.tensorModuleRestrictIso f M N ≪≫
      Tensor.ProductSheaf.tensorModuleCongr ((Scheme.Modules.restrictFunctorIsoPullback f).app M)
        ((Scheme.Modules.restrictFunctorIsoPullback f).app N)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
