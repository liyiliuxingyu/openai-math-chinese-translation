import OAI.Algebra.DepthFive.FourPathLocal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335
namespace LayeredFourPath

/-- 显式保留层坐标的带符号占据数。 -/
def signedOccupation {T σ : Type*} (M : T → σ → ℕ) : T → σ → ℤ :=
  fun t x => M t x

/-- 每条路径在每一层恰好选取一个坐标。 -/
def signedShift {T σ : Type*} [DecidableEq σ]
    (side : T → Bool) (p : T → σ) : T → σ → ℤ :=
  fun t x => (if side t then -1 else 1) * (Finsupp.single (p t) (1 : ℤ)) x

/-- 分层路径的 Fock 系数。 -/
def amplitude {T σ : Type*} [Fintype T]
    (side : T → Bool) (M : T → σ → ℕ) (p : T → σ) : ℝ :=
  ∏ t, LocalMoments.coefficient (side t) (M t (p t))

/-- 全局带符号移位的相容性在每一层都给出局部配对恒等式。 -/
theorem coordinate_matching_of_signedShift {T σ : Type*} [DecidableEq σ]
    (side : T → Bool) (p q r s : T → σ)
    (h : signedShift side p - signedShift side q =
      signedShift side r - signedShift side s) (t : T) :
    Finsupp.single (p t) (1 : ℤ) - Finsupp.single (q t) 1 =
      Finsupp.single (r t) 1 - Finsupp.single (s t) 1 := by
  ext x
  have hx := congrArg (fun f : T → σ → ℤ => f t x) h
  change (Finsupp.single (p t) (1 : ℤ)) x - (Finsupp.single (q t) 1) x =
    (Finsupp.single (r t) 1) x - (Finsupp.single (s t) 1) x
  cases ht : side t <;> simp [signedShift, ht] at hx <;> omega

/-- 实际存在的移位源指标自动满足局部占据数关系。 -/
theorem local_shift_of_signedOccupation {T σ : Type*} [DecidableEq σ]
    (side : T → Bool) (M M' : T → σ → ℕ) (p q : T → σ)
    (h : signedOccupation M' =
      signedOccupation M + signedShift side p - signedShift side q) (t : T) :
    LocalMoments.ShiftRelation (side t) (M t) (M' t) (p t) (q t) := by
  intro x
  have hx := congrArg (fun f : T → σ → ℤ => f t x) h
  change (M' t x : ℤ) = (M t x : ℤ) +
    (if side t then -1 else 1) * (Finsupp.single (p t) (1 : ℤ)) x -
    (if side t then -1 else 1) * (Finsupp.single (q t) (1 : ℤ)) x at hx
  rw [Finsupp.sub_apply]
  rw [hx]
  ring

/-- 有效的四路径系数整体上等于各层局部占据数表项的乘积。 -/
theorem amplitude_four_eq_local_product {T σ : Type*} [Fintype T] [DecidableEq σ]
    (side : T → Bool) (M M' : T → σ → ℕ) (p q r s : T → σ)
    (hmatch : signedShift side p - signedShift side q =
      signedShift side r - signedShift side s)
    (hshift : signedOccupation M' =
      signedOccupation M + signedShift side p - signedShift side q) :
    amplitude side M p * amplitude side M' q * amplitude side M r * amplitude side M' s =
      ∏ t, LocalMoments.localPolynomial (side t) (M t) (p t) (q t) (r t) := by
  exact LocalMoments.four_path_products_eq_localPolynomial_product Finset.univ
    side M M' p q r s
    (fun t _ => coordinate_matching_of_signedShift side p q r s hmatch t)
    (fun t _ => local_shift_of_signedOccupation side M M' p q hshift t)

/-- 将有效源指标上的恒等式推广到补零延拓。不存在的移位源占据数
贡献为零，因此上界估计不需要假定有效源指标集在移位下封闭。 -/
theorem zeroExtended_amplitude_four_le_local_product
    {I T σ : Type*} [Fintype T] [DecidableEq σ]
    (side : T → Bool) (M : I → T → σ → ℕ)
    (hinj : Function.Injective (fun i => signedOccupation (M i)))
    (i : I) (p q r s : T → σ)
    (hmatch : signedShift side p - signedShift side q =
      signedShift side r - signedShift side s) :
    amplitude side (M i) p *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) q) (fun _ => 0)
          (signedOccupation (M i) + signedShift side p - signedShift side q) *
      amplitude side (M i) r *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) s) (fun _ => 0)
          (signedOccupation (M i) + signedShift side p - signedShift side q) ≤
      ∏ t, LocalMoments.localPolynomial (side t) (M i t) (p t) (q t) (r t) := by
  classical
  let x := signedOccupation (M i) + signedShift side p - signedShift side q
  by_cases hx : ∃ k, signedOccupation (M k) = x
  · obtain ⟨k, hk⟩ := hx
    change amplitude side (M i) p *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) q) (fun _ => 0) x *
      amplitude side (M i) r *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) s) (fun _ => 0) x ≤ _
    rw [← hk, hinj.extend_apply, hinj.extend_apply]
    exact (amplitude_four_eq_local_product side (M i) (M k) p q r s hmatch hk).le
  · have hz := Function.extend_apply' (f := fun k => signedOccupation (M k))
      (fun k => amplitude side (M k) q) (fun _ => (0 : ℝ)) x hx
    change amplitude side (M i) p *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) q) (fun _ => 0) x *
      amplitude side (M i) r *
        Function.extend (fun k => signedOccupation (M k))
          (fun k => amplitude side (M k) s) (fun _ => 0) x ≤ _
    rw [hz]
    simp only [mul_zero, zero_mul]
    exact Finset.prod_nonneg (fun t _ => LocalMoments.localPolynomial_nonneg _ _ _ _ _)

end LayeredFourPath
end Problem335

end

end OAI
