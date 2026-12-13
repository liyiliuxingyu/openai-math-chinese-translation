import OAI.Algebra.Finitistic.Rectification.LeftVertexHomology
import OAI.Algebra.Finitistic.Tensor.BalancedVertexFunctor
import OAI.Algebra.Finitistic.Bimodule.BimoduleTensorUnderlying
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleTensorVertexBridge
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- 取值于 B-模范畴的完整张量函子具有先前构造的那些
顶点空间，这里显式计入了标量限制。 -/
def equiv (e : B) (M : ModuleCat.{u} (Enveloping k B)) :
    (LeftVertexHomology.vertex k B e).obj ((BimoduleBalancedTensor.functor k B N).obj M) ≃ₗ[k]
      BalancedVertexFunctor.Space k B e N M where
  toFun x := ⟨x.val, (VertexFunctor.mem_fixed (algebraMap k B) e (LeftVertexHomology.scalar_commute k B e)
      ((BimoduleBalancedTensor.functor k B N).obj M) x.val).1 x.property⟩
  invFun x := ⟨x.val, (VertexFunctor.mem_fixed (algebraMap k B) e (LeftVertexHomology.scalar_commute k B e)
      ((BimoduleBalancedTensor.functor k B N).obj M) x.val).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (BimoduleBalancedTensor.algebraMap_smul k B M N c x.val)

/-- 该比较保留所有诱导的微分和模映射。 -/
def comparison (e : B) : BimoduleBalancedTensor.functor k B N ⋙
    LeftVertexHomology.vertex k B e ≅ BalancedVertexFunctor.functor k B e N :=
  NatIso.ofComponents (fun M => (equiv k B N e M).toModuleIso) (by
    intro M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl)

/-- 与完整 B-模张量积复形的顶点分量之间的具体链比较。 -/
def complexIso (e : B) (P : BiComplex k B) :
    (((LeftVertexHomology.vertex k B e).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P)) ≅
      (((BalancedVertexFunctor.functor k B e N).mapHomologicalComplex (.up ℤ)).obj P) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (comparison k B N e).app (P.X n))
    (fun n m _ => ((comparison k B N e).hom.naturality (P.d n m)).symm)
end LittleFinitistic.BimoduleTensorVertexBridge

end

end OAI
