import OAI.Algebra.Finitistic.Bar.TotalBarFunctor
import OAI.Algebra.Finitistic.Bimodule.BimoduleDerived
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]

/-- 对拟同构作解消，得到投射复形之间的拟同构。 -/
instance barTotalFunctor_map_quasiIso {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((barTotalFunctor k D).map f) := by
  apply (quasiIso_iff_comp_right (K := barTotal k D Z) (L := barTotal k D W)
    ((barTotalFunctor k D).map f) (barTotalAugmentation k D W)).mp
  erw [(barTotalAugmentationNat k D).naturality f]
  exact inferInstanceAs (QuasiIso (barTotalAugmentation k D Z ≫ f))

/-- 加性函子保持非负次投射复形之间的拟同构。
这里利用已证明的同伦等价判据，无须平坦性假设。 -/
theorem additive_map_quasiIso_of_projective (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D)
    [G.Additive] {P Q : ChainComplex (ModuleCat.{u} D) ℕ}
    [∀ n, Projective (P.X n)] [∀ n, Projective (Q.X n)]
    (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map f) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  rw [← he]
  exact (G.mapHomotopyEquiv e).quasiIso_hom

variable (X : Type u) [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- 先对整个输入复形作解消，再应用实际的平衡张量积函子。 -/
def tensorTotalFunctor : ChainComplex (ModuleCat.{u} D) ℕ ⥤ ChainComplex (ModuleCat.{u} D) ℕ :=
  barTotalFunctor k D ⋙
    (BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)

/-- 经解消的张量积构造保持所有拟同构。 -/
instance tensorTotalFunctor_map_quasiIso {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((tensorTotalFunctor k D X).map f) := by
  let : ∀ n, Projective (((barTotalFunctor k D).obj Z).X n) := barTotal_projective k D Z
  let : ∀ n, Projective (((barTotalFunctor k D).obj W).X n) := barTotal_projective k D W
  exact additive_map_quasiIso_of_projective D (BimoduleTensor.tensorFunctor k D X)
    ((barTotalFunctor k D).map f)

/-- 当输入为投射链复形时，即使 X 不平坦，对增广取张量积也给出拟同构。
由此可将该构造与对这一投射模型取张量积等同起来。 -/
instance tensorTotalAugmentation_quasiIso (P : ChainComplex (ModuleCat.{u} D) ℕ)
    [∀ n, Projective (P.X n)] :
    QuasiIso (((BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (barTotalAugmentation k D P)) := by
  let : ∀ n, Projective ((barTotal k D P).X n) := barTotal_projective k D P
  exact additive_map_quasiIso_of_projective D (BimoduleTensor.tensorFunctor k D X)
    (barTotalAugmentation k D P)

/-- 如第 6 节所述，从右侧开始反复作解消并取平衡张量积。
仍须另行证明这与独立确定符号的具体多重 bar 复形等同。 -/
def tensorTotalIterate : ℕ → (ChainComplex (ModuleCat.{u} D) ℕ ⥤ ChainComplex (ModuleCat.{u} D) ℕ)
  | 0 => 𝟭 _
  | r+1 => tensorTotalIterate r ⋙ tensorTotalFunctor k D X

instance tensorTotalIterate_map_quasiIso (r : ℕ) {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((tensorTotalIterate k D X r).map f) := by
  induction r with
  | zero => exact inferInstanceAs (QuasiIso f)
  | succ r ih =>
    let := ih
    exact tensorTotalFunctor_map_quasiIso k D X ((tensorTotalIterate k D X r).map f)
end DerivedBar

end

end OAI
