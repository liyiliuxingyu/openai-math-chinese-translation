import OAI.Algebra.Finitistic.Bar.MultibarBlocks
import OAI.Algebra.Finitistic.Bar.TwoSidedBarFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.Multibar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- 具体模式上外侧的 D-作用就是其首个槽位上的作用。 -/
@[reducible] instance patternModule : (p : List Bool) → Module D (patternTerm k D X N p)
  | [] => inferInstanceAs (Module D N)
  | false :: p => inferInstanceAs (Module D (D ⊗[k] patternTerm k D X N p))
  | true :: p => inferInstanceAs (Module D (X ⊗[k] patternTerm k D X N p))

instance patternTower : (p : List Bool) → IsScalarTower k D (patternTerm k D X N p)
  | [] => inferInstanceAs (IsScalarTower k D N)
  | false :: p => inferInstanceAs (IsScalarTower k D (D ⊗[k] patternTerm k D X N p))
  | true :: p => inferInstanceAs (IsScalarTower k D (X ⊗[k] patternTerm k D X N p))

omit [Module D X] [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X]
  [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X] [Module D N] [IsScalarTower k D N] in
/-- 在开头添入 i 个 D 槽位恰好得到 i 重自由 bar 项。 -/
theorem term_pattern (i : ℕ) (p : List Bool) :
    DerivedBar.term k D (patternTerm k D X N p) i =
      patternTerm k D X N (List.replicate i false ++ p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simpa only [DerivedBar.term, List.replicate_succ, List.cons_append, patternTerm] using
      congrArg (fun V : ModuleCat k => ModuleCat.of k (D ⊗[k] V)) ih

/-- 底层的域上张量积模一致，外侧的作用也一致。 -/
def termPatternIso (i : ℕ) (p : List Bool) :
    ModuleCat.of D (DerivedBar.term k D (patternTerm k D X N p) i) ≅
      ModuleCat.of D (patternTerm k D X N (List.replicate i false ++ p)) := by
  induction i with
  | zero => exact Iso.refl _
  | succ i ih =>
    let e := ih.toLinearEquiv
    exact (AlgebraTensorModule.congr (LinearEquiv.refl D D) (e.restrictScalars k)).toModuleIso

/-- 范畴中典范的标量作用与给定相容标量作用之间的相干性。 -/
def freeBarObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (i : ℕ) :
    ((DerivedBar.barFunctor k D).obj (ModuleCat.of D V)).X i ≅
      ModuleCat.of D (DerivedBar.term k D V (i+1)) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  exact Iso.refl _

/-- 任取 X 双模作为系数时同样成立的相干性。 -/
def twoSidedBarObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (i : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj (ModuleCat.of D V)).X i ≅
      ModuleCat.of D (X ⊗[k] DerivedBar.term k D V i) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  exact Iso.refl _

/-- 自由 bar 项与具体首块之间的相干性。 -/
def freeBarPatternIso (i : ℕ) (p : List Bool) :
    ((DerivedBar.barFunctor k D).obj (ModuleCat.of D (patternTerm k D X N p))).X i ≅
      ModuleCat.of D (patternTerm k D X N (List.replicate (i+1) false ++ p)) :=
  freeBarObjIso k D (patternTerm k D X N p) i ≪≫ termPatternIso k D X N (i+1) p

/-- 双边 bar 项与其具体 X 和 D 槽位之间的相干性。 -/
def twoSidedBarPatternIso (i : ℕ) (p : List Bool) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj
      (ModuleCat.of D (patternTerm k D X N p))).X i ≅
      ModuleCat.of D (patternTerm k D X N (true :: (List.replicate i false ++ p))) :=
  twoSidedBarObjIso k D X (patternTerm k D X N p) i ≪≫
    (AlgebraTensorModule.congr (LinearEquiv.refl D X)
      ((termPatternIso k D X N i p).toLinearEquiv.restrictScalars k)).toModuleIso
end DerivedBar.Multibar

end

end OAI
