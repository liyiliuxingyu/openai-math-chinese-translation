import OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalMaps
import OAI.Algebra.Finitistic.Ordinary.OrdinaryRestrictionHomology
import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalQuasiIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- 实际的张量总复形构造是一个函子，在每个复形上都保留外侧作用。 -/
def totalFunctor : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} S) ℤ where
  obj Z := total k S A Q Z p hp
  map f := totalMap k S A Q f p hp
  map_id Z := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change termInputMap k S A Q (𝟙 Z) (p i) (n + -(p i)) (z i) = z i
    rw [termInputMap_id]
    rfl
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change termInputMap k S A Q (f ≫ g) (p i) (n + -(p i)) (z i) =
      termInputMap k S A Q g (p i) (n + -(p i)) (termInputMap k S A Q f (p i) (n + -(p i)) (z i))
    rw [termInputMap_comp]
    rfl

/-- 遗忘作用所得的链比较映射关于全部输入复形具有自然性。 -/
def forgetTotalFunctorIso :
    totalFunctor k S A Q p hp ⋙ (ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ) ≅
    ComplexTensor.finiteTotalFunctor k A (rightComplex k S A Q) p hp :=
  NatIso.ofComponents (fun Z => forgetTotalIso k S A Q Z p hp)
    (fun f => forgetTotalIso_natural k S A Q f p hp)

/-- 若各项作为右模是投射的，则保留外侧作用的张量积保持任意拟同构。
不对两个输入复形作任何限制。 -/
theorem totalFunctor_quasiIso
    [∀ i, Module.Projective Aᵐᵒᵖ (ComplexTensor.rightTerm k A (rightComplex k S A Q) (p i))]
    {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso ((totalFunctor k S A Q p hp).map f) := by
  apply (RestrictionHomology.quasiIso_iff (algebraMap k S) _).mp
  let g := ((ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ)).map
    (totalMap k S A Q f p hp)
  have := ComplexTensor.finiteTotalMap_quasiIso k A (rightComplex k S A Q) f p hp
  have hg : QuasiIso (g ≫ (forgetTotalIso k S A Q Z' p hp).hom) := by
    dsimp only [g]
    rw [forgetTotalIso_natural]
    infer_instance
  exact (quasiIso_iff_comp_right g (forgetTotalIso k S A Q Z' p hp).hom).mp hg
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
