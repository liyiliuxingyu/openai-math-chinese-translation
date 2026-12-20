/-
改编自 AINTLIB 中的文件
  projects/ModularCurves/ModularCurves/ForMathlib/SchemeModuleBaseCech.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.ProductForget
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.CoefficientCechComplex
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 形式余积与遗忘函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FormalCoproductForget

noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite _root_.AlgebraicGeometry
universe u

noncomputable def evalOpForgetIsoApp
    {C : Type u} [Category.{u} C] (R : Type u) [Ring R]
    (P : Cᵒᵖ ⥤ ModuleCat.{u} R) (V : (FormalCoproduct C)ᵒᵖ) :
    (((FormalCoproduct.evalOp C (ModuleCat.{u} R)).obj P ⋙
        Module.ProductForget.moduleForget R).obj V) ≅
      (((FormalCoproduct.evalOp C AddCommGrpCat.{u}).obj
        (P ⋙ Module.ProductForget.moduleForget R)).obj V) := by
  change (Module.ProductForget.moduleForget R).obj
      (∏ᶜ fun i : V.unop.I => P.obj (op (V.unop.obj i))) ≅
    ∏ᶜ fun i : V.unop.I =>
      (Module.ProductForget.moduleForget R).obj (P.obj (op (V.unop.obj i)))
  exact Module.ProductForget.modulePiForgetIso R fun i => P.obj (op (V.unop.obj i))

/-- 在形式余积上对模值预层求值，
与遗忘到加法群可交换。 -/
noncomputable def evalOpForgetIso
    {C : Type u} [Category.{u} C] (R : Type u) [Ring R]
    (P : Cᵒᵖ ⥤ ModuleCat.{u} R) :
    (FormalCoproduct.evalOp C (ModuleCat.{u} R)).obj P ⋙
        Module.ProductForget.moduleForget R ≅
      (FormalCoproduct.evalOp C AddCommGrpCat.{u}).obj
        (P ⋙ Module.ProductForget.moduleForget R) :=
  NatIso.ofComponents (evalOpForgetIsoApp R P) (by
        intro V W f
        exact Module.ProductForget.modulePiForgetIso_naturality R
          (fun i : V.unop.I => P.obj (op (V.unop.obj i)))
          (fun i : W.unop.I => P.obj (op (W.unop.obj i)))
          f.unop.f (fun i => P.map (f.unop.φ i).op))

/-- 从模的乘积遗忘后所得的加法群到加法群的乘积的求值比较映射
与每个投影可交换。 -/
@[reassoc]
theorem evalOpForgetIso_hom_π
    {C : Type u} [Category.{u} C] (R : Type u) [Ring R]
    (P : Cᵒᵖ ⥤ ModuleCat.{u} R)
    (V : (FormalCoproduct C)ᵒᵖ) (i : V.unop.I) :
    (evalOpForgetIso R P).hom.app V ≫
        Pi.π (fun j => (Module.ProductForget.moduleForget R).obj
          (P.obj (op (V.unop.obj j)))) i =
      (Module.ProductForget.moduleForget R).map
        (Pi.π (fun j => P.obj (op (V.unop.obj j))) i) :=
  Module.ProductForget.modulePiForgetIso_hom_π R
    (fun j => P.obj (op (V.unop.obj j))) i

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FormalCoproductForget
