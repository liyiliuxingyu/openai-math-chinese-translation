import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace TorsionFreeZeroDivisors.BlockGrid

/-- 将单位区间等分成 N 个半开小区间。 -/
def cell (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨⌊(N : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg x))).mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hN)⟩

theorem same_cell {N : ℕ} (hN : 0 < N) {x y : ℝ} (he : cell N hN x = cell N hN y) :
    |Int.fract x - Int.fract y| < 1 / (N : ℝ) := by
  have hf := congrArg Fin.val he
  dsimp [cell] at hf
  have hx0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg x))
  have hy0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg y))
  have hx1 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract x)
  have hy1 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract y)
  rw [hf] at hx0 hx1
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [abs_lt]
  constructor
  · apply (neg_lt_iff_pos_add).mpr
    apply (mul_pos_iff_of_pos_left hNr).mp
    have hi : (N : ℝ) * (1 / N) = 1 := by field_simp
    nlinarith
  · apply (lt_div_iff₀ hNr).mpr
    nlinarith

/-- 由抽屉原理同时逼近全部 d 个坐标，分母的精确
上界为 N^d。 -/
theorem simultaneous {d N : ℕ} (hN : 0 < N) (a : Fin d → ℝ) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ N ^ d ∧
      ∃ z : Fin d → ℤ, ∀ i, |(u : ℝ) * a i - (z i : ℝ)| < 1 / (N : ℝ) := by
  classical
  let code : Fin (N ^ d + 1) → (Fin d → Fin N) :=
    fun k i => cell N hN ((k.val : ℝ) * a i)
  obtain ⟨j, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp)
  have diff (j k : Fin (N^d+1)) (hjk : j.val < k.val) (he : code j = code k) :
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ N^d ∧
        ∃ z : Fin d → ℤ, ∀ i, |(u : ℝ)*a i - (z i : ℝ)| < 1/(N : ℝ) := by
    refine ⟨k.val-j.val, by omega, by omega,
      (fun i => ⌊(k.val : ℝ)*a i⌋ - ⌊(j.val : ℝ)*a i⌋), ?_⟩
    intro i
    have hi := same_cell hN (congrFun he i).symm
    have hcast : ((k.val-j.val : ℕ) : ℝ) = (k.val : ℝ) - j.val :=
      Nat.cast_sub (Nat.le_of_lt hjk)
    simpa only [code] using (by
      rw [hcast, Int.cast_sub]
      convert hi using 1
      simp only [Int.fract]
      ring_nf)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hjk | hkj
  · exact diff j k hjk he
  · exact diff k j hkj he.symm

/-- 将同时逼近的结果缩放，得到共同的区块
尺度 s=L/(uR)，每个指定偏移量的误差至多为 R/N。 -/
theorem scale_approximation {d N : ℕ} (hN : 0 < N)
    (L R : ℝ) (hL : 0 < L) (hR : 0 < R) (offset : Fin d → ℝ) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ N^d ∧
      ∃ z : Fin d → ℤ,
        let s := L / ((u : ℝ)*R)
        0 < s ∧ L / ((N^d : ℕ)*R) ≤ s ∧ s ≤ L/R ∧
          ∀ i, |offset i / s - R*(z i : ℝ)| < R / N := by
  obtain ⟨u, hu, hub, z, hz⟩ := simultaneous hN (fun i => offset i / L)
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (0 : ℝ) < (N^d : ℕ) := by positivity
  refine ⟨u,hu,hub,z,?_,?_,?_,?_⟩
  · exact div_pos hL (mul_pos hur hR)
  · exact div_le_div_of_nonneg_left hL.le (mul_pos hur hR)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hub) hR.le)
  · apply div_le_div_of_nonneg_left hL.le hR
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ u by exact_mod_cast hu) hR.le
  · intro i
    have he := mul_lt_mul_of_pos_left (hz i) hR
    have hscalar : offset i / (L / ((u : ℝ)*R)) - R*(z i : ℝ) =
        R*((u : ℝ)*(offset i/L) - (z i : ℝ)) := by field_simp
    rw [hscalar, abs_mul, abs_of_pos hR]
    simpa [div_eq_mul_inv, mul_assoc] using he

end TorsionFreeZeroDivisors.BlockGrid

/-! 精确的半整数对齐，包含反射时的端点约定。
当 |a/s-ν| 趋于零时，一致缺额界与 s 之比也趋于零，
无须对指定的实数网格尺度 s 取整。 -/
namespace TorsionFreeZeroDivisors.BlockAlignment

section
open scoped Classical

/-- 半整数中心落在某个实区间内的边的整数指标。 -/
def positions (lo hi : ℝ) : Finset ℤ := Finset.Ico ⌈lo-1/2⌉ ⌈hi-1/2⌉

theorem mem_positions {lo hi : ℝ} {q : ℤ} :
    q ∈ positions lo hi ↔ lo ≤ (q : ℝ)+1/2 ∧ (q : ℝ)+1/2 < hi := by
  simp only [positions,Finset.mem_Ico,Int.ceil_le,Int.lt_ceil]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- 反向区间或空的实区间也适用。 -/
theorem card_lower (lo hi : ℝ) : hi-lo-1 ≤ ((positions lo hi).card : ℝ) := by
  have h1 := Int.le_ceil (lo-1/2)
  have h2 := Int.ceil_lt_add_one (lo-1/2)
  have h3 := Int.le_ceil (hi-1/2)
  have h4 : (⌈hi-1/2⌉-⌈lo-1/2⌉ : ℤ) ≤ ((positions lo hi).card : ℤ) := by
    simp only [positions,Int.card_Ico]
    exact Int.self_le_toNat _
  have h5 : ((⌈hi-1/2⌉ : ℤ) : ℝ)-⌈lo-1/2⌉ ≤ ((positions lo hi).card : ℝ) := by exact_mod_cast h4
  linarith

theorem card_upper {lo hi : ℝ} (hab : lo ≤ hi) :
    ((positions lo hi).card : ℝ) ≤ hi-lo+1 := by
  have hc : ⌈lo-1/2⌉ ≤ ⌈hi-1/2⌉ := Int.ceil_mono (by linarith)
  have he : ((positions lo hi).card : ℤ) = ⌈hi-1/2⌉-⌈lo-1/2⌉ := by
    simp only [positions,Int.card_Ico]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hc)
  have he' : ((positions lo hi).card : ℝ) = ((⌈hi-1/2⌉ : ℤ) : ℝ)-⌈lo-1/2⌉ := by exact_mod_cast he
  have h1 := Int.le_ceil (lo-1/2)
  have h2 := Int.ceil_lt_add_one (hi-1/2)
  linarith

def block (s : ℝ) (k : ℤ) : Finset ℤ := positions ((k : ℝ)*s) (((k : ℝ)+1)*s)

def affine (reverse : Bool) (a q : ℤ) : ℤ := if reverse then a-1-q else q+a

def partnerIndex (reverse : Bool) (ν k : ℤ) : ℤ := if reverse then ν-k-1 else k+ν

def overlap (s : ℝ) (reverse : Bool) (a k ν : ℤ) : Finset ℤ :=
  (block s k).filter (fun q => affine reverse a q ∈ block s (partnerIndex reverse ν k))

/-- 中心区间在平移和反射后均得以保留。多留出一个
单位的余量即可消除开端点与闭端点的区别。 -/
theorem core_subset (s : ℝ) (reverse : Bool) (a k ν : ℤ) :
    positions ((k : ℝ)*s+(|a-(ν : ℝ)*s|+1))
      (((k : ℝ)+1)*s-(|a-(ν : ℝ)*s|+1)) ⊆ overlap s reverse a k ν := by
  intro q hq
  obtain ⟨hlo,hhi⟩ := mem_positions.mp hq
  have ha0 := abs_nonneg ((a : ℝ)-(ν : ℝ)*s)
  have ha1 := le_abs_self ((a : ℝ)-(ν : ℝ)*s)
  have ha2 := neg_abs_le ((a : ℝ)-(ν : ℝ)*s)
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · apply mem_positions.mpr
    constructor <;> linarith
  · apply mem_positions.mpr
    cases reverse <;> simp only [affine,partnerIndex,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_add,Int.cast_sub,Int.cast_one] <;> constructor <;> nlinarith

/-- 对给定的精确网格和带符号等距映射显式给出 o(s) 的缺额。 -/
theorem overlap_deficit (s : ℝ) (hs : 0 ≤ s) (reverse : Bool) (a k ν : ℤ) :
    (((block s k).card - (overlap s reverse a k ν).card : ℕ) : ℝ) ≤
      2*|a-(ν : ℝ)*s|+4 := by
  have hlo := card_lower ((k : ℝ)*s+(|a-(ν : ℝ)*s|+1))
    (((k : ℝ)+1)*s-(|a-(ν : ℝ)*s|+1))
  have hsub := Finset.card_le_card (core_subset s reverse a k ν)
  have hsub' : ((positions ((k : ℝ)*s+(|a-(ν : ℝ)*s|+1))
    (((k : ℝ)+1)*s-(|a-(ν : ℝ)*s|+1))).card : ℝ) ≤ (overlap s reverse a k ν).card := by exact_mod_cast hsub
  have hhi := card_upper (lo := (k : ℝ)*s) (hi := ((k : ℝ)+1)*s) (by nlinarith)
  have hcard : (overlap s reverse a k ν).card ≤ (block s k).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.cast_sub hcard]
  dsimp [block] at *
  linarith

/-- 大于所在区块一半的重叠部分，比与之不相交的任何重叠部分都大。 -/
theorem dominant_unique {B D E : Finset ℤ} (hD : D ⊆ B) (hE : E ⊆ B)
    (hdis : Disjoint D E) (hd : B.card < 2*D.card) (he : B.card < 2*E.card) : False := by
  have hc : D.card+E.card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hD hE)
  omega

end

open scoped Classical BigOperators

def inverseOffset (reverse : Bool) (a : ℤ) : ℤ := if reverse then a else -a

theorem affine_inverse (reverse : Bool) (a q : ℤ) :
    affine reverse (inverseOffset reverse a) (affine reverse a q) = q := by
  cases reverse <;> simp [affine,inverseOffset]

theorem affine_injective (reverse : Bool) (a : ℤ) : Function.Injective (affine reverse a) :=
  Function.LeftInverse.injective (affine_inverse reverse a)

theorem partner_inverse (reverse : Bool) (ν k : ℤ) :
    partnerIndex reverse (inverseOffset reverse ν) (partnerIndex reverse ν k) = k := by
  cases reverse <;> simp [partnerIndex,inverseOffset]; omega

/-- 配对区块上的重叠部分恰为第一处重叠部分的像。 -/
def overlapEquiv (s : ℝ) (reverse : Bool) (a k ν : ℤ) :
    overlap s reverse a k ν ≃
      overlap s reverse (inverseOffset reverse a) (partnerIndex reverse ν k) (inverseOffset reverse ν) where
  toFun q := ⟨affine reverse a q.val, by
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp q.property
    apply Finset.mem_filter.mpr
    exact ⟨hp,by rw [affine_inverse,partner_inverse]; exact hq⟩⟩
  invFun q := ⟨affine reverse (inverseOffset reverse a) q.val,by
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp q.property
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · rwa [partner_inverse] at hp
    · have he : affine reverse a (affine reverse (inverseOffset reverse a) q.val) = q.val := by
        cases reverse <;> simp [affine,inverseOffset]
      rw [he]
      exact hq⟩
  left_inv q := Subtype.ext (affine_inverse reverse a q.val)
  right_inv q := by
    apply Subtype.ext
    cases reverse <;> simp [affine,inverseOffset]

theorem block_disjoint (s : ℝ) (hs : 0 < s) {k j : ℤ} (hne : k ≠ j) :
    Disjoint (block s k) (block s j) := by
  apply Finset.disjoint_left.mpr
  intro q hk hj
  obtain ⟨hk0,hk1⟩ := mem_positions.mp hk
  obtain ⟨hj0,hj1⟩ := mem_positions.mp hj
  rcases lt_or_gt_of_ne hne with hkj | hjk
  · have hh : (k : ℝ)+1 ≤ j := by exact_mod_cast hkj
    nlinarith
  · have hh : (j : ℝ)+1 ≤ k := by exact_mod_cast hjk
    nlinarith

def blockCount (s : ℝ) (ell : ℕ) : ℕ := ⌊(ell : ℝ)/s⌋₊

def tail (s : ℝ) (ell : ℕ) : Finset ℤ := positions ((blockCount s ell : ℝ)*s) ell

theorem count_bound (s : ℝ) (hs : 0 < s) (ell : ℕ) :
    (blockCount s ell : ℝ)*s ≤ ell ∧ (ell : ℝ) < (blockCount s ell+1)*s := by
  have h1 := Nat.floor_le (div_nonneg (Nat.cast_nonneg ell) hs.le)
  have h2 := Nat.lt_floor_add_one ((ell : ℝ)/s)
  constructor
  · exact (le_div_iff₀ hs).mp h1
  · exact (div_lt_iff₀ hs).mp h2

theorem tail_bound (s : ℝ) (hs : 0 < s) (ell : ℕ) :
    ((tail s ell).card : ℝ) ≤ s+1 := by
  have he := count_bound s hs ell
  have hh := card_upper he.1
  dsimp [tail]
  linarith

/-- 实际划分为若干完整区块与末尾片段。 -/
theorem full_or_tail (s : ℝ) (hs : 0 < s) (ell : ℕ) {q : ℤ}
    (hq : q ∈ positions 0 ell) :
    (∃ k : Fin (blockCount s ell), q ∈ block s k.val) ∨ q ∈ tail s ell := by
  obtain ⟨hq0,hq1⟩ := mem_positions.mp hq
  by_cases he : (q : ℝ)+1/2 < (blockCount s ell : ℝ)*s
  · let k := ⌊((q : ℝ)+1/2)/s⌋₊
    have hk : k < blockCount s ell := by
      apply (Nat.floor_lt (div_nonneg hq0 hs.le)).mpr
      exact (div_lt_iff₀ hs).mpr he
    left
    refine ⟨⟨k,hk⟩,?_⟩
    apply mem_positions.mpr
    simp only [Int.cast_natCast]
    exact ⟨(le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hq0 hs.le)),
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (((q : ℝ)+1/2)/s))⟩
  · right
    exact mem_positions.mpr ⟨not_lt.mp he,hq1⟩

/-- 完整区块全部位于其所属的带标记链内。 -/
theorem full_subset (s : ℝ) (hs : 0 < s) (ell : ℕ) (k : Fin (blockCount s ell)) :
    block s k.val ⊆ positions 0 ell := by
  intro q hq
  obtain ⟨hlo,hhi⟩ := mem_positions.mp hq
  apply mem_positions.mpr
  have hk : (k.val : ℝ)+1 ≤ blockCount s ell := by exact_mod_cast k.isLt
  have he := (count_bound s hs ell).1
  simp only [Int.cast_natCast] at hlo hhi
  constructor
  · have hkn : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    nlinarith
  · nlinarith

/-- 若某网格区块位于一个比较区间内且两端各留有一个区块的余量，
则其指定的目标区块完整存在。负偏移和反射的情形也包括在内。 -/
theorem partner_full (s : ℝ) (hs : 0 < s) (reverse : Bool) (a k ν : ℤ)
    (lo hi ell : ℝ) (herr : |(a : ℝ)-(ν : ℝ)*s| ≤ s)
    (hlo : lo ≤ (k : ℝ)*s-s) (hhi : ((k : ℝ)+1)*s+s ≤ hi)
    (htarget : if reverse then 0 ≤ (a : ℝ)-hi ∧ (a : ℝ)-lo ≤ ell
      else 0 ≤ lo+(a : ℝ) ∧ hi+(a : ℝ) ≤ ell) :
    0 ≤ partnerIndex reverse ν k ∧ ((partnerIndex reverse ν k : ℤ)+1 : ℝ)*s ≤ ell := by
  have he1 : (a : ℝ)-(ν : ℝ)*s ≤ s := (le_abs_self _).trans herr
  have he2 : -s ≤ (a : ℝ)-(ν : ℝ)*s := by
    have hh := neg_abs_le ((a : ℝ)-(ν : ℝ)*s)
    linarith
  cases reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,partnerIndex,
    Int.cast_add,Int.cast_sub,Int.cast_one] at htarget ⊢
  · constructor
    · have hz : (0 : ℝ) ≤ (k : ℝ)+(ν : ℝ) := by nlinarith [htarget.1]
      exact_mod_cast hz
    · nlinarith [htarget.2]
  · constructor
    · have hz : (0 : ℝ) ≤ (ν : ℝ)-(k : ℝ)-1 := by nlinarith [htarget.1]
      exact_mod_cast hz
    · nlinarith [htarget.2]

theorem inverse_error (reverse : Bool) (a ν : ℤ) (s : ℝ) :
    |(inverseOffset reverse a : ℝ)-(inverseOffset reverse ν : ℝ)*s| =
      |(a : ℝ)-(ν : ℝ)*s| := by
  cases reverse
  · simp only [inverseOffset,Bool.false_eq_true,ite_false,Int.cast_neg]
    have he : -(a : ℝ)- -(ν : ℝ)*s = -((a : ℝ)-(ν : ℝ)*s) := by ring
    rw [he,abs_neg]
  · rfl

/-- 单个实数切分点附近的例外网格指标数一致有界。 -/
def nearCut (s t : ℝ) : Finset ℤ := Finset.Icc ⌈t/s-5⌉ ⌊t/s+5⌋

theorem mem_nearCut (s t : ℝ) (k : ℤ) :
    k ∈ nearCut s t ↔ |(k : ℝ)-t/s| ≤ 5 := by
  simp only [nearCut,Finset.mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem nearCut_card (s t : ℝ) : (nearCut s t).card ≤ 11 := by
  have h1 := Int.le_ceil (t/s-5)
  have h2 := Int.floor_le (t/s+5)
  have hi : ⌊t/s+5⌋+1-⌈t/s-5⌉ ≤ (11 : ℤ) := by
    have hr : ((⌊t/s+5⌋ : ℤ) : ℝ)+1-⌈t/s-5⌉ ≤ 11 := by linarith
    exact_mod_cast hr
  simp only [nearCut,Int.card_Icc]
  omega

/-- 若一个区块含有被比较的位置，且避开两个端点的
邻域，则它严格位于该比较区间的内部且远离两端。 -/
theorem margin_of_not_near (s : ℝ) (hs : 0 < s) (lo hi : ℝ) (k q : ℤ)
    (hq : q ∈ block s k) (hdom : q ∈ positions lo hi)
    (hnlo : k ∉ nearCut s lo) (hnhi : k ∉ nearCut s hi) :
    lo ≤ (k : ℝ)*s-s ∧ ((k : ℝ)+1)*s+s ≤ hi := by
  have hlo := not_le.mp (mt (mem_nearCut s lo k).mpr hnlo)
  have hhi := not_le.mp (mt (mem_nearCut s hi k).mpr hnhi)
  obtain ⟨hk0,hk1⟩ := mem_positions.mp hq
  obtain ⟨hq0,hq1⟩ := mem_positions.mp hdom
  rcases (lt_abs.mp hlo) with hl | hl
  · have hz : 5+lo/s < (k : ℝ) := by linarith
    have hz' := (div_lt_iff₀ hs).mp (show lo/s < (k : ℝ)-5 by linarith)
    constructor
    · nlinarith
    · rcases (lt_abs.mp hhi) with hh | hh
      · have ht := (div_lt_iff₀ hs).mp (show hi/s < (k : ℝ)-5 by linarith)
        nlinarith
      · have ht := (lt_div_iff₀ hs).mp (show (k : ℝ)+5 < hi/s by linarith)
        nlinarith
  · have ht := (lt_div_iff₀ hs).mp (show (k : ℝ)+5 < lo/s by linarith)
    nlinarith

end TorsionFreeZeroDivisors.BlockAlignment

/-! 由原比较配对提取各区块出现位置的实际部分匹配。
保留每次比较的两侧，因此一个区块不能通过
合并几次短比较与自身相连。 -/

end

end OAI
