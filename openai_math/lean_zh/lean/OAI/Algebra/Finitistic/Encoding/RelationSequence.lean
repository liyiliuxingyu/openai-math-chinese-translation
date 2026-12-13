import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import OAI.Algebra.Finitistic.Encoding.QuadraticEncoding
import OAI.Algebra.Finitistic.Rectification.RectificationAcyclic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace LittleFinitistic.RelationSequence
open CategoryTheory CategoryTheory.Limits
open QuadraticEncoding

variable {k : Type*} [Field k] {d t : ℕ} (P : Relations k d t)

/-- 长度为二的路径的实际关系子空间、全体这类路径所成的空间及相应商空间。 -/
noncomputable def sequence : ShortComplex (ModuleCat k) where
  X₁ := ModuleCat.of k (relationSpace P)
  X₂ := ModuleCat.of k (Paths k d)
  X₃ := ModuleCat.of k (Paths k d ⧸ relationSpace P)
  f := ModuleCat.ofHom
    { toFun := fun x => x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  g := ModuleCat.ofHom
    { toFun := (relationSpace P).mkQ
      map_add' := (relationSpace P).mkQ.map_add
      map_smul' := (relationSpace P).mkQ.map_smul }
  zero := by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- 没有出现附加关系，路径商序列确实正合。 -/
theorem sequence_shortExact : (sequence P).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (relationSpace P).mkQ x = 0 ↔ ∃ y : relationSpace P, (y : Paths k d) = x
    constructor
    · intro hx
      exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero _).1 hx⟩,rfl⟩
    · rintro ⟨y,hy⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (hy ▸ y.property)
  · exact (relationSpace P).injective_subtype
  · exact (relationSpace P).mkQ_surjective

/-- 该正合列在基域上有一个实际的分裂。 -/
noncomputable def sequenceSplitting : (sequence P).Splitting :=
  (sequence_shortExact P).splittingOfProjective

/-- 对这一确切的子空间，原稿所用的有限关系基确实存在。 -/
noncomputable def relationBasis : Module.Basis (Fin (Module.finrank k (relationSpace P))) k
    (relationSpace P) := by
  letI : Module.Free k (relationSpace P) := Module.Free.of_divisionRing k (relationSpace P)
  exact Module.finBasis k (relationSpace P)

/-- 将分裂的路径序列与一个复形作张量积，或对其应用任意加性
实现函子，都得到具体复形的短正合列。 -/
theorem realized_sequence_shortExact {C : Type*} [Category C] [Abelian C]
    (F : ModuleCat k ⥤ CochainComplex C ℤ) [F.Additive] :
    ((sequence P).map F).ShortExact :=
  ((sequenceSplitting P).map F).shortExact

/-- 作这样的实现后，(0,2) 对应的相伴分次总复形无环。 -/
theorem realized_sequence_total_acyclic {C : Type*} [Category C] [Abelian C]
    (F : ModuleCat k ⥤ CochainComplex C ℤ) [F.Additive] :
    (RectificationTotal.total ((sequence P).map F).g ((sequence P).map F).f
      (Homotopy.ofEq ((sequence P).map F).zero)).Acyclic :=
  RectificationAcyclic.short_exact_total_acyclic _ (realized_sequence_shortExact P F)
end LittleFinitistic.RelationSequence

end OAI
