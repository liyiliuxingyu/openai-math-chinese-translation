import OAI.Algebra.Finitistic.Bimodule.BimoduleTensorVertexBridge
import OAI.Algebra.Finitistic.Localization.NativeArrowBridge
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.TensorArrowComparison
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- 先对右模的顶点分量取张量积，再将其与完整左 B-模张量积的相应顶点分量
相等同，并保持原来的平衡张量等价类。 -/
def component (e : B) (he : e*e=e) (M : ModuleCat.{u} (Enveloping k B)) :
    (BalancedTensor.tensorFunctor k B N).obj ((BimoduleVertex.functor k B e).obj M) ≅
      (LeftVertexHomology.vertex k B e).obj ((BimoduleBalancedTensor.functor k B N).obj M) :=
  (BalancedVertexImage.equiv k B M e he N).toModuleIso ≪≫
    (BimoduleTensorVertexBridge.equiv k B N e M).symm.toModuleIso

/-- 张量积与取顶点分量之间的比较保持每个原有的满足支撑条件的箭头的
左乘作用，无须假设求值模平坦。 -/
theorem arrow_square (ei ej a : B) (hi : ei*ei=ei) (hj : ej*ej=ej) (ha : ej*a=a)
    (M : ModuleCat.{u} (Enveloping k B)) :
    (BalancedTensor.tensorFunctor k B N).map
        ((ArrowVertex.arrow k B ei ej a ha).app M) ≫ (component k B N ej hj M).hom =
      (component k B N ei hi M).hom ≫
        (LeftVertexHomology.arrow k B ei ej a ha).app ((BimoduleBalancedTensor.functor k B N).obj M) := by
  let l := ((BalancedTensor.tensorFunctor k B N).map
    ((ArrowVertex.arrow k B ei ej a ha).app M) ≫ (component k B N ej hj M).hom).hom
  let r := ((component k B N ei hi M).hom ≫
    (LeftVertexHomology.arrow k B ei ej a ha).app
      ((BimoduleBalancedTensor.functor k B N).obj M)).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change l x = r x
  induction x using BalancedTensor.induction_on with
  | hz => exact l.map_zero.trans r.map_zero.symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (l.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (r.map_add x y).symm)

/-- 取值于 B-模范畴的完整张量函子的自然比较。 -/
def comparison (e : B) (he : e*e=e) :
    BimoduleVertex.functor k B e ⋙ BalancedTensor.tensorFunctor k B N ≅
      BimoduleBalancedTensor.functor k B N ⋙ LeftVertexHomology.vertex k B e :=
  BalancedVertexFunctor.comparison k B e he N ≪≫
    (BimoduleTensorVertexBridge.comparison k B N e).symm

def complexIso (e : B) (he : e*e=e) (P : BiComplex k B) :
    (((BalancedTensor.tensorFunctor k B N).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleVertex.functor k B e).mapHomologicalComplex (.up ℤ)).obj P)) ≅
    (((LeftVertexHomology.vertex k B e).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => component k B N e he (P.X n))
    (fun n m _ => ((comparison k B N e he).hom.naturality (P.d n m)).symm)

/-- 完整的链复形比较映射与原来的左乘箭头相容。 -/
theorem complex_arrow_square (ei ej a : B) (hi : ei*ei=ei) (hj : ej*ej=ej) (ha : ej*a=a)
    (P : BiComplex k B) :
    ((BalancedTensor.tensorFunctor k B N).mapHomologicalComplex (.up ℤ)).map
        (ArrowVertex.arrowComplex k B ei ej a ha P) ≫ (complexIso k B N ej hj P).hom =
      (complexIso k B N ei hi P).hom ≫
        ((LeftVertexHomology.arrow k B ei ej a ha).mapHomologicalComplex (.up ℤ)).app
          (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact arrow_square k B N ei ej a hi hj ha (P.X n)
end LittleFinitistic.TensorArrowComparison

end

end OAI
