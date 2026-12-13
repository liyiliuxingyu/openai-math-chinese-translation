import OAI.Algebra.Finitistic.Bar.MultibarSigns
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open scoped TensorProduct
open TensorProduct TrivSqZeroExt
noncomputable section

namespace DerivedBar.Multibar
universe u

/-- `false` 记录 D 槽位，`true` 记录 X 槽位。最前面的 D 单独处理。 -/
def count : List Bool → ℕ
  | [] => 0
  | false :: p => count p
  | true :: p => count p + 1

/-- 先出现 D 槽位、后出现 X 槽位的有序对数。 -/
def inversions : List Bool → ℕ
  | [] => 0
  | false :: p => count p + inversions p
  | true :: p => inversions p

/-- r+1 个块长，即使 r=0 也不会因空列表而产生歧义。 -/
def Blocks : ℕ → Type
  | 0 => ℕ
  | r+1 => ℕ × Blocks r

def total : (r : ℕ) → Blocks r → ℕ
  | 0, i => i
  | r+1, (i, tail) => i + total r tail

/-- 该递归和恰好等于 Σⱼ (r-j)iⱼ。 -/
def exponent : (r : ℕ) → Blocks r → ℕ
  | 0, _ => 0
  | r+1, (i, tail) => (r+1)*i + exponent r tail

def pattern : (r : ℕ) → Blocks r → List Bool
  | 0, i => List.replicate i false
  | r+1, (i, tail) => List.replicate i false ++ true :: pattern r tail

@[simp] theorem count_bases (i : ℕ) (p : List Bool) :
    count (List.replicate i false ++ p) = count p := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, count] using ih

@[simp] theorem inversions_bases (i : ℕ) (p : List Bool) :
    inversions (List.replicate i false ++ p) = i * count p + inversions p := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, inversions, count_bases, ih]
    rw [Nat.succ_mul]
    omega

@[simp] theorem count_pattern (r : ℕ) (b : Blocks r) : count (pattern r b) = r := by
  induction r with
  | zero => simpa [pattern, count] using count_bases b []
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp [pattern, count, ih]

/-- 实际字长与源上同调次数 -r-Σiⱼ 相对应。 -/
@[simp] theorem length_pattern (r : ℕ) (b : Blocks r) :
    (pattern r b).length = r + total r b := by
  induction r with
  | zero =>
    change ℕ at b
    simp [pattern, total]
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp only [pattern, List.length_append, List.length_replicate, List.length_cons, ih, total]
    omega

/-- 组合缩放因子恰为 prop:bar-splitting 中的分量因子。 -/
@[simp] theorem inversions_pattern (r : ℕ) (b : Blocks r) :
    inversions (pattern r b) = exponent r b := by
  induction r with
  | zero =>
    change ℕ at b
    simpa [pattern, exponent, inversions, count] using inversions_bases b []
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp [pattern, inversions, count, exponent, ih, Nat.mul_comm]

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- 按指定 D/X 模式在 k 上迭代作张量积，末项为 N。
这些 bar 项中不使用 D 上的普通张量积。 -/
@[reducible] def patternTerm : List Bool → ModuleCat k
  | [] => ModuleCat.of k N
  | false :: p => ModuleCat.of k (D ⊗[k] patternTerm p)
  | true :: p => ModuleCat.of k (X ⊗[k] patternTerm p)

/-- 从每个 D/X 张量积到相应 A-bar 项的包含映射。 -/
def embed : (p : List Bool) → patternTerm k D X N p →ₗ[k]
    DerivedBar.term k (TrivSqZeroExt D X) N p.length
  | [] => LinearMap.id
  | false :: p => TensorProduct.map (inlAlgHom k D X).toLinearMap (embed p)
  | true :: p => TensorProduct.map ((inrHom D X).restrictScalars k) (embed p)

/-- 逐槽位投影回指定的张量积，由此证明没有丢失任何张量关系。 -/
def extract : (p : List Bool) → DerivedBar.term k (TrivSqZeroExt D X) N p.length →ₗ[k]
    patternTerm k D X N p
  | [] => LinearMap.id
  | false :: p => TensorProduct.map (fstHom k D X).toLinearMap (extract p)
  | true :: p => TensorProduct.map ((sndHom D X).restrictScalars k) (extract p)

/-- 每个块的包含映射都有具体的线性左逆。 -/
theorem extract_embed (p : List Bool) (v : patternTerm k D X N p) :
    extract k D X N p (embed k D X N p v) = v := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using TensorProduct.inductionOn with
      | tmul a v =>
        change a ⊗ₜ[k] extract k D X N p (embed k D X N p v) = a ⊗ₜ[k] v
        rw [ih]
      | add v w hv hw => simp only [map_add, hv, hw]

/-- 每个张量积都嵌入其所属的计数子空间。 -/
theorem embed_mem (p : List Bool) (v : patternTerm k D X N p) :
    embed k D X N p v ∈ SquareZero.weight k D X N p.length (count p) := by
  induction p with
  | nil => exact Submodule.subset_span (SquareZero.Word.nil v)
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using TensorProduct.inductionOn with
      | tmul a v =>
        first
        | exact SquareZero.base_tmul_mem a (ih v)
        | exact SquareZero.ideal_tmul_mem a (ih v)
      | add v w hv hw =>
        simpa only [map_add] using Submodule.add_mem _ hv hw

/-- 在具体模式张量上计算所构造的符号算子的值。 -/
theorem signedProjection_embed (p : List Bool) (v : patternTerm k D X N p) :
    SquareZero.signedProjection k D X N p.length (count p) (embed k D X N p v) =
      (-1 : k)^(inversions p) • embed k D X N p v := by
  induction p with
  | nil => simp [embed, count, inversions, SquareZero.signedProjection]
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using TensorProduct.inductionOn with
      | tmul a v =>
        first
        | change SquareZero.signedProjection k D X N (p.length+1) (count p)
            ((inl a : TrivSqZeroExt D X) ⊗ₜ[k] embed k D X N p v) = _
          rw [SquareZero.signedProjection_base, ih, TensorProduct.tmul_smul, smul_smul,
            ← pow_add]
          rfl
        | change SquareZero.signedProjection k D X N (p.length+1) (count p+1)
            ((inr a : TrivSqZeroExt D X) ⊗ₜ[k] embed k D X N p v) = _
          rw [SquareZero.signedProjection_ideal_succ, ih, TensorProduct.tmul_smul]
          rfl
      | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- 源块张量积，包括外侧的 D 系数。 -/
abbrev blockTerm (r : ℕ) (b : Blocks r) := D ⊗[k] patternTerm k D X N (pattern r b)

def blockEmbed (r : ℕ) (b : Blocks r) : blockTerm k D X N r b →ₗ[D]
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N (pattern r b).length :=
  AlgebraTensorModule.lTensor D D (embed k D X N (pattern r b))

def blockExtract (r : ℕ) (b : Blocks r) :
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N (pattern r b).length →ₗ[D]
      blockTerm k D X N r b :=
  AlgebraTensorModule.lTensor D D (extract k D X N (pattern r b))

theorem blockExtract_embed (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    blockExtract k D X N r b (blockEmbed k D X N r b v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] extract k D X N (pattern r b) (embed k D X N (pattern r b) v) = _
    rw [extract_embed]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- 实际的块张量映射为单射，无须假设 D 上的平坦性。 -/
theorem blockEmbed_injective (r : ℕ) (b : Blocks r) :
    Function.Injective (blockEmbed k D X N r b) :=
  Function.LeftInverse.injective (blockExtract_embed k D X N r b)

theorem blockEmbed_mem (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    blockEmbed k D X N r b v ∈
      SquareZero.twoSidedWeight k D X N (pattern r b).length r := by
  induction v using TensorProduct.inductionOn with
  | tmul d v =>
    have h := SquareZero.tensor_weight_mem d (embed_mem k D X N (pattern r b) v)
    simpa only [count_pattern, blockEmbed, AlgebraTensorModule.lTensor_tmul] using h
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

/-- 每个源块上的 D-线性缩放因子恰为 (-1)^(Σⱼ(r-j)iⱼ)。 -/
theorem sign_on_block (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    SquareZero.twoSidedSignedProjection k D X N (pattern r b).length r
      (blockEmbed k D X N r b v) =
        (-1 : k)^(exponent r b) • blockEmbed k D X N r b v := by
  induction v using TensorProduct.inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] SquareZero.signedProjection k D X N (pattern r b).length r
      (embed k D X N (pattern r b) v) = _
    have h := signedProjection_embed k D X N (pattern r b) v
    rw [count_pattern, inversions_pattern] at h
    rw [h, TensorProduct.tmul_smul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]
end DerivedBar.Multibar

end

end OAI
