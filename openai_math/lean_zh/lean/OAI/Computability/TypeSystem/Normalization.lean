import OAI.Computability.TypeSystem.Restriction
import OAI.Computability.TypeSystem.Components
import OAI.Computability.TypeSystem.Signed
import OAI.Computability.TypeSystem.OneChild
import OAI.Computability.TypeSystem.ObservationCandidates
import OAI.Computability.TypeSystem.Diagonal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace PureTypeSystem

section
universe u
open Classical

/-- 有限剖面分量的关系排除命题。这个内部命题
由弱规范化性推出，主定理并未将其作为假设。 -/
def RelationalExclusion {S : Type u} (P : Specification S) : Prop :=
  ∀ C, IsComponent (PrimaryEdge P) C →
    (∃ I ∈ C, SignedPath (PrimaryEdge P) I I true) →
    (∃ I J K, ProfileTriple P I J K ∧ I ∈ C ∧ J ∈ C ∧ K ∈ C) →
    ¬ ForbiddenConfiguration P C

/-- 三个具体候选模型都严格按原文的分类讨论选取。
排除条件有独立的接口，未隐含在任何候选模型的定律中。 -/
theorem interfaces_of_exclusion {S : Type u} [Fintype S] {P : Specification S}
    (Ω : ContextTower P) (hw : SystemWeaklyNormalizing P) (he : RelationalExclusion P)
    (C : Set (Set S)) (hC : IsComponent (PrimaryEdge P) C) :
    Nonempty (ComponentInterface.{u,u} Ω hw C) := by
  by_cases ho : ∃ I ∈ C, SignedPath (PrimaryEdge P) I I true
  · by_cases ht : ∃ I J K, ProfileTriple P I J K ∧ I ∈ C ∧ J ∈ C ∧ K ∈ C
    · exact ⟨ObservationValues.componentInterface Ω C (he C hC ho ht) hC⟩
    · exact ⟨OneChildInterpretation.componentInterface Ω C hw hC
        (fun h hi hj hk => ht ⟨_,_,_,h,hi,hj,hk⟩)⟩
  · exact ⟨SignedInterpretation.componentInterface Ω hC hw
      (fun I hi hp => ho ⟨I,hi,hp⟩)⟩

theorem finite_normalization_of_exclusion {S : Type u} [Fintype S] {P : Specification S}
    (hw : SystemWeaklyNormalizing P) (he : RelationalExclusion P) :
    SystemStronglyNormalizing P := by
  apply stronglyNormalizing_of_application
  intro Γ f a D E hf ha hsf hsa
  obtain ⟨s,t,hat⟩ := hf.has_axiom
  let Ω := ContextTowerConstruction.tower P hat
  exact application_sn_of_ground Ω hw
    (all_ground_eq_top Ω hw (interfaces_of_exclusion Ω hw he)) hf ha hsf hsa

/-- 限制到有限情形仍保留开放上下文、标注及原文的全部规则。
因此，只要对有限规约证明带类型的关系排除命题，主定理就得证。
这里没有用仅适用于有限情形的结论替代主定理。 -/
theorem normalization_of_finite_exclusion
    (exclude : ∀ (S : Type u) [Fintype S] (P : Specification S),
      SystemWeaklyNormalizing P → RelationalExclusion P)
    {S : Type u} {P : Specification S} (hw : SystemWeaklyNormalizing P) :
    SystemStronglyNormalizing P := by
  by_contra hn
  obtain ⟨Γ,f,a,D,E,hf,ha,hsf,hsa,hbad⟩ := exists_bad_application hn
  have htype := HasType.application hf ha
  obtain ⟨F,Γ',M',T',ht,hn',hw'⟩ := htype.finite_counterexample hbad hw
  have hsn := finite_normalization_of_exclusion hw' (exclude _ _ hw')
  exact hn' (hsn Γ' ht.valid M' ⟨T',.inl ht⟩)

end

universe u
open Labelled
/-- 在实际的有限外围上下文中，利用具体的推论式编码
证明关系排除命题，无需将其作为公理引入。 -/
theorem relational_exclusion {S : Type u} [Fintype S] {P : Specification S}
    (hw : SystemWeaklyNormalizing P) : RelationalExclusion P := by
  intro C hC ho ht hf
  obtain ⟨Γ,γ,hΓ,⟨L⟩⟩ := LogicSetup.exists_setup C hC ho ht
  obtain ⟨K,⟨R⟩⟩ := ChannelSetup.exists_setup_return (L := L) hC ho hf
  let KY := L.quantifiers K.logicalVertex K.directLogical
  let KP := L.quantifiers K.predVertex K.directPred
  obtain ⟨b,hb,mb⟩ := R.specialized_formed.relational_bottom KY KP
  exact no_proof_at_target hw hΓ
    ⟨.terminal (L.witnesses.allData L.base L.triple.codomain),L.witnesses.normal L.base L.triple.codomain⟩ hb mb

/-- 对每个 PTS，整个系统的弱规范化蕴含强规范化，
这也涵盖任意的分类符类型、非函数性规则及带标注的项。 -/
theorem weak_implies_strong {S : Type u} (P : Specification S)
    (h : SystemWeaklyNormalizing P) : SystemStronglyNormalizing P :=
  normalization_of_finite_exclusion (fun _ _ _ hw => relational_exclusion hw) h
end PureTypeSystem

end OAI
