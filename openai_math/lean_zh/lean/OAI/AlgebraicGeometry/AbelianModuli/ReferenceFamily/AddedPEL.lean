import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.PEL.Objects
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Level.Data
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 附加级结构的 PEL 问题 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AddedPEL

noncomputable section

/-! 附加级结构的 PEL 问题在同一个带极化族上保留两个标记。
按构造，忘掉一个标记仍保持该族的作用、Rosati 条件和
李代数的秩。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [NumberField.IsCMField E] [Field K]
  {s N L : ℕ} {P : Datum.RankThreePELDatum E s} {iota : E →+* K}
  {T : Over (Spec (.of K))}

/-- 带辅助级结构的 PEL 对象，连同定义在同一个阿贝尔概形上
的指定标记。 -/
structure AddedPELLevel (P : Datum.RankThreePELDatum E s) (iota : E →+* K)
    (L N : ℕ) (T : Over (Spec (.of K))) where
  auxiliary : PEL.Objects.PELObject P iota L T
  prescribed : auxiliary.polarized.abelian.FullLevel N

namespace AddedPELLevel

def forgetAuxiliary (A : AddedPELLevel P iota L N T) : PEL.Objects.PELObject P iota N T where
  polarized := (Level.Data.AddedFullLevel.mk A.auxiliary.polarized A.prescribed).forgetAuxiliary
  action := A.auxiliary.action
  rosati := A.auxiliary.rosati
  lieRanks := A.auxiliary.lieRanks

/-- 添加辅助标记时，只须给出该标记，
无须另给 PEL 作用或另加比较假设。 -/
def ofPrescribed (A : PEL.Objects.PELObject P iota N T) (α : A.polarized.abelian.FullLevel L) :
    AddedPELLevel P iota L N T where
  auxiliary := {
    polarized := {
      abelian := A.polarized.abelian
      dual := A.polarized.dual
      polarization := A.polarized.polarization
      level := α }
    action := A.action
    rosati := A.rosati
    lieRanks := A.lieRanks }
  prescribed := A.polarized.level

@[simp] theorem forget_ofPrescribed (A : PEL.Objects.PELObject P iota N T)
    (α : A.polarized.abelian.FullLevel L) :
    (ofPrescribed A α).forgetAuxiliary = A := rfl

def swap (A : AddedPELLevel P iota L N T) : AddedPELLevel P iota N L T :=
  ofPrescribed A.auxiliary A.prescribed

@[simp] theorem swap_swap (A : AddedPELLevel P iota L N T) : A.swap.swap = A := rfl

/-- 也可以从带指定级结构的对象出发，选取它的辅助满级结构，
以此描述双级问题。 -/
def prescribedDescription : AddedPELLevel P iota L N T ≃
    (Σ A : PEL.Objects.PELObject P iota N T, A.polarized.abelian.FullLevel L) where
  toFun A := ⟨A.forgetAuxiliary, A.auxiliary.polarized.level⟩
  invFun A := ofPrescribed A.1 A.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- 任意两个辅助标记恰好相差常值级结构函子的一个实际自同构。
这给出了标记纤维上的下降关系，此时尚未证明
模概形上的下降有效。 -/
theorem unique_auxiliary_change (A : PEL.Objects.PELObject P iota N T)
    (α β : A.polarized.abelian.FullLevel L) :
    ∃! change : HilbertConstruction.Abelian.Schemes.AbelianScheme.constantLevelFunctor (3 * s) L T.left ≅
        HilbertConstruction.Abelian.Schemes.AbelianScheme.constantLevelFunctor (3 * s) L T.left,
      change ≪≫ α = β := Level.Data.existsUnique_change_of_frame α β

end AddedPELLevel

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AddedPEL
