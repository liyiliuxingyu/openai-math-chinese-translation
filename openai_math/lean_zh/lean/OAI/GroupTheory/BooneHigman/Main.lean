import OAI.GroupTheory.BooneHigman.ActionEnvelope
import OAI.GroupTheory.BooneHigman.Diagrams
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

/-!
包含给定群的中间单群、有限呈示的传递与 Boone–Higman 等价性。
-/

namespace FiniteAlgebraicEnvelopes
universe u

/-- 由作用包络构造得到的包含给定群的可数单群。 -/

theorem input_countable_simple_extension (G : Type u) [Group G] [Group.FG G]
    (hG : HasDecidableWordProblem G) :
    ∃ (H : Type u) (_ : Group H), Countable H ∧ IsSimpleGroup H ∧
      ∃ f : G →* H, Function.Injective f := by
  obtain ⟨Γ,hΓ,X,hX,hfp,hcount,hinf,hfaith,htwo,hstab,f,hf⟩ := envelope G hG
  let := hfp
  let : Countable Γ := by
    obtain ⟨n,φ,hφ,_⟩ := hfp.out
    exact Function.Surjective.countable hφ
  let := hcount
  let := hinf
  let := hfaith
  refine ⟨TwistedBrinThompson.group (Γ:=Γ) (X:=X),inferInstance,inferInstance,
    inferInstance,(TwistedBrinThompson.embedding (X:=X)).comp f,?_⟩
  exact TwistedBrinThompson.embedding_injective.comp hf

/-- 包含给定群的有限生成可数单群。 -/

theorem input_finitely_generated_simple_extension (G : Type u) [Group G] [Group.FG G]
    (hG : HasDecidableWordProblem G) :
    ∃ (H : Type u) (_ : Group H), Group.FG H ∧ Countable H ∧ IsSimpleGroup H ∧
      ∃ f : G →* H, Function.Injective f := by
  obtain ⟨Γ,hΓ,X,hX,hfp,hcount,hinf,hfaith,htwo,hstab,f,hf⟩ := envelope G hG
  let := hfp
  let : Countable Γ := by
    obtain ⟨n,φ,hφ,_⟩ := hfp.out
    exact Function.Surjective.countable hφ
  let : Group.FG Γ := by
    obtain ⟨n,φ,hφ,_⟩ := hfp.out
    exact Group.fg_of_surjective hφ
  let := hcount
  let := hinf
  let := hfaith
  let : MulAction.IsPretransitive Γ X := ⟨by
    intro a b
    obtain ⟨a',ha⟩ := exists_ne a
    obtain ⟨b',hb⟩ := exists_ne b
    obtain ⟨g,hg,hg'⟩ := htwo a a' b b' (Ne.symm ha) (Ne.symm hb)
    exact ⟨g,hg⟩⟩
  let x : X := Classical.arbitrary X
  refine ⟨TwistedBrinThompson.group (Γ:=Γ) (X:=X),inferInstance,
    TwistedBrinThompson.Generators.finite_generation x,inferInstance,
    inferInstance,(TwistedBrinThompson.embedding (X:=X)).comp f,?_⟩
  exact TwistedBrinThompson.embedding_injective.comp hf

end FiniteAlgebraicEnvelopes

namespace FiniteAlgebraicEnvelopes.TwistedBrinThompson
universe u v
variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X]

/-- 对于点稳定子有限生成的忠实
2 重传递作用，给出相应扭曲有限坐标图群的具体有限呈示。 -/
theorem finitelyPresented [Group.IsFinitelyPresented Γ] [Infinite X]
    [FaithfulSMul Γ X]
    (htwo : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ∃ g : Γ, g • x₁ = y₁ ∧ g • x₂ = y₂)
    (hstab : ∀ x : X, Group.FG (MulAction.stabilizer Γ x)) :
    Group.IsFinitelyPresented (group (Γ:=Γ) (X:=X)) := by
  classical
  let : MulAction.IsPretransitive Γ X := ⟨by
    intro a b
    obtain ⟨a',ha⟩ := exists_ne a
    obtain ⟨b',hb⟩ := exists_ne b
    obtain ⟨g,hg,_⟩ := htwo a a' b b' (Ne.symm ha) (Ne.symm hb)
    exact ⟨g,hg⟩⟩
  let x : X := Classical.arbitrary X
  obtain ⟨y,hy⟩ := exists_ne x
  let : Group.FG (Generators.Seed (Γ:=Γ) x) := by
    obtain ⟨n,φ,hφ,_⟩ := Group.IsFinitelyPresented.out (G:=Generators.Seed (Γ:=Γ) x)
    exact Group.fg_of_surjective hφ
  let := hstab x
  obtain ⟨s,hs⟩ := Group.fg_def.mp (inferInstance : Group.FG (Generators.Seed (Γ:=Γ) x))
  obtain ⟨t,ht⟩ := Group.fg_def.mp (inferInstance : Group.FG (MulAction.stabilizer Γ x))
  exact Group.IsFinitelyPresented.equiv
    (Generators.endpointEquivalence x s t y hs ht (Ne.symm hy) htwo)

end FiniteAlgebraicEnvelopes.TwistedBrinThompson

namespace FiniteAlgebraicEnvelopes
universe u

/-- 利用已证明的作用包络构造以及所得具体单群的完整有限呈示，
证明 Boone–Higman 等价命题的正向蕴涵。 -/
theorem main_forward (G : Type u) [Group G] [Group.FG G]
    (hG : HasDecidableWordProblem G) : EmbedsInFinitelyPresentedSimpleGroup G := by
  obtain ⟨Γ,hΓ,X,hX,hfp,hcount,hinf,hfaith,htwo,hstab,f,hf⟩ := envelope G hG
  let := hfp
  let := hcount
  let := hinf
  let := hfaith
  refine ⟨TwistedBrinThompson.group (Γ:=Γ) (X:=X),inferInstance,
    TwistedBrinThompson.finitelyPresented htwo hstab,inferInstance,
    (TwistedBrinThompson.embedding (X:=X)).comp f,?_⟩
  exact TwistedBrinThompson.embedding_injective.comp hf

/-- 手稿中的定理 1.1，适用于任意有限生成的输入群，包括
有限群和平凡群，且要求字问题确实可由算法判定。 -/
theorem main (G : Type u) [Group G] [Group.FG G] :
    HasDecidableWordProblem G ↔ EmbedsInFinitelyPresentedSimpleGroup G :=
  ⟨main_forward G, main_reverse G⟩

end FiniteAlgebraicEnvelopes

end

end OAI
