import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.Logic.Function.Iterate
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u v
variable {C : Type u} [Category.{v} C] {F G : C ⥤ C}

/-- 通过一个实际的自然同构等同每个对象上的相应迭代。 -/
def functorObjectIteration (e : F ≅ G) (r : ℕ) (Y : C) :
    (F.obj^[r]) Y ≅ (G.obj^[r]) Y := by
  induction r with
  | zero => exact Iso.refl _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F.mapIso ih ≪≫ e.app _

/-- 通过实际反复施用的函子转移对象同构。 -/
def mapObjectIteration (F : C ⥤ C) {X Y : C} (e : X ≅ Y) (r : ℕ) :
    (F.obj^[r]) X ≅ (F.obj^[r]) Y := by
  induction r with
  | zero => exact e
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F.mapIso ih
end LittleFinitistic

end

end OAI
