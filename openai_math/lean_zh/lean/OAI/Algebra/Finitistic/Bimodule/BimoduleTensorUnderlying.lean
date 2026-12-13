import OAI.Algebra.Finitistic.Bimodule.BimoduleTensorFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleBalancedTensor
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- 忘掉实际的左 B-作用后，恰好得到原来的平衡张量积向量空间。 -/
def underlyingEquiv (M : ModuleCat.{u} (Enveloping k B)) :
    (ModuleCat.restrictScalars (algebraMap k B)).obj ((functor k B N).obj M) ≃ₗ[k]
      (BalancedTensor.tensorFunctor k B N).obj ((forgetRight k B).obj M) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := algebraMap_smul k B M N c x

/-- 该比较具有自然性，并保留实际的底层映射和微分。 -/
def underlyingComparison : functor k B N ⋙ ModuleCat.restrictScalars (algebraMap k B) ≅
    forgetRight k B ⋙ BalancedTensor.tensorFunctor k B N :=
  NatIso.ofComponents (fun M => (underlyingEquiv k B N M).toModuleIso) (by
    intros M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

/-- 有限维输入向量空间给出有限维平衡张量积空间。 -/
instance finite (M : ModuleCat.{u} (Enveloping k B))
    [FiniteDimensional k (Input k B M)] [FiniteDimensional k N] :
    FiniteDimensional k (Tensor k B M N) := by
  dsimp [Tensor]
  infer_instance
end LittleFinitistic.BimoduleBalancedTensor

end

end OAI
