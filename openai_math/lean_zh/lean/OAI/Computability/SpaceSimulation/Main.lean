import OAI.Computability.SpaceSimulation.OneTape.Caps
import OAI.Computability.SpaceSimulation.OneTape.Growth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
依照 OpenAI 的《用五分之二次幂空间模拟单带时间计算》，
在五分之二次幂空间内进行单带机模拟。给定时间上限和时间未知
两种情形的界都计入全部中间工作存储空间，且访问器与模拟器
均固定，不依赖于输入或时间上限。
-/

namespace Fifths
namespace Single
open Entry Cost
variable {X : Type} (M : Single X)

/-- 通常的限时访问条件。对数以二为底（Cost.Log n =
(n+2) 以二为底的对数）。各常数均为实数。 -/
def Access (A : M.Sym) (p q : ℝ) (x : List X) (T : ℕ) : Prop :=
  ∀ (h : M.Tag) (l : ℤ), Inside T l →
    ∃ s : ℕ, (s:ℝ) ≤ p * (Log T)^q ∧
      A.Within (binaryIn x (M.arg T h l)) (M.sensor x h l) s

/-- 对访问器所有满足承诺条件的运行，将界放宽为逐点的
整数界。由于参数为整数，向下取整是否取到最紧的界并不重要。 -/
theorem accessed (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) :
    ∃ d c : ℕ, ∀ (x : List X) (T : ℕ), M.Access A p q x T →
      M.Gives A x T (c*(bound d T + 1)) := by
  obtain ⟨d,c,h⟩ := absorbs p q hp
  refine ⟨d,c,?_⟩
  intro x T e g u a
  obtain ⟨s,g,l⟩ := e g u a
  exact l.mono (by exact_mod_cast g.trans (h T))

/-- 将二进制编码的时间上限作为单独的只读参数。所有满足承诺条件的
输入与上限组合共用同一个模拟器。空间具有实数值的逐点上界
（特别地，也得到一个软 O 界）。`exponent` = 2/5。 -/
theorem capped [Fintype X] (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ (N : TM X Unit M.Outcome) (e : ℕ) (c : ℝ), 0 < c ∧
      ∀ (x : List X) (T : ℕ), 2 ≤ T → M.Access A p q x T →
        ∃ b : ℕ, N.Within (binaryIn x (fun _ => T)) (M.outcome x T) b ∧
          (b:ℝ) ≤ c*(T:ℝ)^exponent*(Log T)^e := by
  classical
  obtain ⟨d,c,H⟩ := M.accessed A p q hp
  let I := {i : List X × ℕ // 2 ≤ i.2 ∧ M.Access A p q i.1 i.2}
  let x := fun i : I => i.val.1
  let T := fun i : I => i.val.2
  let S := fun i : I => bound d (T i)
  let f := fun i : I => M.outcome (x i) (T i)
  let e : M.Outcome ↪ ℕ := ⟨Entry.code,Entry.code_inj _⟩
  have l : Comp x S T (fun i => e (f i)) :=
    M.cappedRegister A d (Comp.refl (capFits d T)) (Scaled.refl S)
      ⟨c,fun i => H (x i) (T i) i.property.2⟩
  obtain ⟨N,u,w⟩ := Comp.withBinary (M.finish M.beginState) e l
  refine ⟨N,d+2,((u:ℝ)+1)*2*factor d,?_,?_⟩
  · have := fpos d; positivity
  intro x t g h
  exact ⟨_,w (⟨(x,t),g,h⟩ : I),scaledReal d u g⟩

/-- 模拟器无需输入时间上限，实际时间 t 仅用于
陈述上界。若到 t 时已停机，则报告该结果。
在承诺条件下，模拟器会在所述空间界内停机。 -/
theorem unknown [Fintype X] (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ (N : TM X Empty M.Outcome) (e : ℕ) (c : ℝ), 0 < c ∧
      ∀ (x : List X), (∀ T, 2 ≤ T → M.Access A p q x T) →
        ∀ (t : ℕ), (M.outcome x t).2 = true →
          ∃ b, N.Within (files x) (M.outcome x t) b ∧
            (b:ℝ) ≤ c*((t:ℝ)+2)^exponent*(Log t)^e := by
  classical
  obtain ⟨d,c,H⟩ := M.accessed A p q hp
  let I := {i : List X × ℕ //
    (∀ T, 2 ≤ T → M.Access A p q i.1 T) ∧ (M.outcome i.1 i.2).2 = true}
  let x := fun i : I => i.val.1
  let t := fun i : I => i.val.2
  let S := fun i : I => bound d (t i + 2)
  let f := fun i : I => M.outcome (x i) (t i)
  let e : M.Outcome ↪ ℕ := ⟨Entry.code,Entry.code_inj _⟩
  have l : Comp x S (fun _ => 0) (fun i => e (f i)) :=
    M.noCapRegister A d c (fun i : I => i.property.2)
      (fun (i : I) T p => H (x i) T (i.property.1 T p))
  obtain ⟨N,u,w⟩ := Comp.withoutBinary (M.finish M.beginState) e l
  refine ⟨N,d+2,((u:ℝ)+1)*2*factor d*2^(d+2),?_,?_⟩
  · have := fpos d; positivity
  intro x h t q
  exact ⟨_,w (⟨(x,t),h,q⟩ : I),scaledShift d u t⟩

end Single
end Fifths

end OAI
