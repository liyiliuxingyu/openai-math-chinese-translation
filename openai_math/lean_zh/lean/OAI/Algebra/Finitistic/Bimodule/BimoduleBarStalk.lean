import OAI.Algebra.Finitistic.Bimodule.BimoduleBarIteration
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

/-- 包含零次的支撑区间给出有限总复形的指标。
普通解消的区间 [-length,0] 自动满足这一条件。 -/
def zeroDegreeIndex (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper) :
    Fin ((res.data.upper-res.data.lower).toNat+1) :=
  Classical.choose (intervalDegrees_covers res.data.lower res.data.upper 0 ⟨hlo,hhi⟩)

theorem zeroDegreeIndex_eq (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper) :
    res.data.degrees (zeroDegreeIndex res hlo hhi) = 0 :=
  Classical.choose_spec (intervalDegrees_covers res.data.lower res.data.upper 0 ⟨hlo,hhi⟩)

/-- 将链复形中的单项复形延拓到整数指标，得到原生的整数指标单项复形。 -/
def integerSingleIso (N : ModuleCat.{u} B) :
    (DerivedBar.integerQ B).obj ((ChainComplex.single₀ _).obj N) ≅
      DerivedCategory.Q.obj (singleInput B N) :=
  DerivedCategory.Q.mapIso
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat N 0 0 (by simp))

/-- 将原生整数指标单项复形上的实际原生迭代与
第 6 节的带指标多重 bar 复形等同起来。无须预设 bar 比较结论。 -/
def nativeStalkIndexedIso (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper)
    (N : ModuleCat.{u} B) (r : ℕ) :
    (nativeIterate res r).obj (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (nativeIterate res r).mapIso (integerSingleIso N).symm ≪≫
    nativeIterateIndexedIso res (zeroDegreeIndex res hlo hhi)
      (zeroDegreeIndex_eq res hlo hhi) N r

/-- 这里的函子迭代就是在对象上通常意义下的反复应用
原生的整数指标导出张量积。 -/
theorem nativeIterate_obj (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    (nativeIterate res r).obj Y = (res.data.derived.obj^[r]) Y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change res.data.derived.obj ((nativeIterate res r).obj Y) = _
    rw [ih,Function.iterate_succ_apply']
end LittleFinitistic.BimoduleTotal

end

end OAI
