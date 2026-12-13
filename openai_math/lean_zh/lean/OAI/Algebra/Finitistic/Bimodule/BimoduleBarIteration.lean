import OAI.Algebra.Finitistic.Bimodule.BimoduleBarComparisonIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)
variable (i₀ : Fin ((res.data.upper-res.data.lower).toNat+1)) (hi₀ : res.data.degrees i₀=0)

/-- 迭代保留完整左作用的、以整数为指标的原生导出自函子。 -/
def nativeIterate : ℕ → (DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B))
  | 0 => 𝟭 _
  | r+1 => nativeIterate r ⋙ res.data.derived

/-- 增广比较映射在实际的局部化链复形范畴上自然地迭代。
这给出了实际导出函子之间的等同，超出了向量空间层面的比较。 -/
def nativeBarIterateIso : (r : ℕ) →
    DerivedBar.chainToIntegerDerived B ⋙ nativeIterate res r ≅
      DerivedBar.derivedTensorIterate k B (barModule (X := X)) r ⋙ DerivedBar.chainToIntegerDerived B
  | 0 => (Functor.rightUnitor _) ≪≫ (Functor.leftUnitor _).symm
  | r+1 =>
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (nativeBarIterateIso r) res.data.derived ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (DerivedBar.derivedTensorIterate k B (barModule (X := X)) r)
        (nativeBarIso res i₀ hi₀) ≪≫
      (Functor.associator _ _ _).symm

/-- 在延拓后的链复形输入上，原生迭代给出手稿中的实际递归 bar 总复形，
其微分包括端点面映射减去其余面映射的水平部分和带符号的垂直部分。 -/
def nativeIterateMultibarIso (Z : ChainComplex (ModuleCat.{u} B) ℕ) (r : ℕ) :
    (nativeIterate res r).obj ((DerivedBar.integerQ B).obj Z) ≅
      (DerivedBar.integerQ B).obj (DerivedBar.explicitMultibar k B (barModule (X := X)) r Z) :=
  (nativeIterate res r).mapIso ((DerivedBar.chainToIntegerDerivedIso B).app Z).symm ≪≫
    (nativeBarIterateIso res i₀ hi₀ r).app ((DerivedBar.chainQ B).obj Z) ≪≫
    (DerivedBar.chainToIntegerDerived B).mapIso
      (DerivedBar.derivedIterateMultibarIso k B (barModule (X := X)) Z r) ≪≫
    (DerivedBar.chainToIntegerDerivedIso B).app _

/-- 对集中于零次的模，同一原生导出迭代由第 6 节中实际的
带指标多重 bar 复形表示，保留所有模作用。 -/
def nativeIterateIndexedIso (N : ModuleCat.{u} B) (r : ℕ) :
    (nativeIterate res r).obj ((DerivedBar.integerQ B).obj ((ChainComplex.single₀ _).obj N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (nativeIterate res r).mapIso
      ((DerivedBar.chainToIntegerDerivedIso B).app ((ChainComplex.single₀ _).obj N)).symm ≪≫
    (nativeBarIterateIso res i₀ hi₀ r).app ((DerivedBar.chainQ B).obj ((ChainComplex.single₀ _).obj N)) ≪≫
    DerivedBar.integerDerivedIterateIndexedIso B k (barModule (X := X)) N r
end LittleFinitistic.BimoduleTotal

end

end OAI
