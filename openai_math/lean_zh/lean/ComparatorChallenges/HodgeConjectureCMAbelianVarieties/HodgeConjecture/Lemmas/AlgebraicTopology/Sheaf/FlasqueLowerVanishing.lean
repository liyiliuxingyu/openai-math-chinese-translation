/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueBoundedBelow

namespace OAI.AlgebraicTopology.Sheaf.FlasqueLowerVanishing

open _root_.TopCat
open _root_.TopCat.Sheaf
open _root_.TopCat.Sheaf.IsFlasque

/-!
# 松层系数复形的整体低次消失性

如果下有界层复形各项均为松层，且在不高于 `M` 的各次均正合，
则其整体截面复形也在相同的次数范围内正合。这里只用到所述
初始范围内的条件。

证明先用归纳法确立该范围内的循环层均为松层，再应用
循环层所处的短正合列。这是带支撑半纯性证明中从局部到整体的步骤。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace _root_.HomologicalComplex

universe u

section
namespace TopCat
open _root_.TopCat
namespace IsFlasque
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque
namespace BoundedBelowComplex
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

variable {X : TopCat.{u}} (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 在起始的正合范围内，循环层均为松层。 -/
lemma cycles_isFlasque_add_nat_of_exact_le (N M : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ i, i ≤ M → K.ExactAt i) (hflasque : ∀ i, (K.X i).IsFlasque)
    (m : ℕ) (hm : N + (m : ℤ) ≤ M) :
    (K.cycles (N + (m : ℤ))).IsFlasque := by
  induction m with
  | zero =>
      let S := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex K (N - 1)
      have hS : S.ShortExact := by
        apply _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex_shortExact
        simpa only [sub_add_cancel] using hK N (by simpa using hm)
      have hsource : IsZero S.X₂ := K.isZero_of_isStrictlyGE N (N - 1) (by omega)
      let : Epi S.g := hS.epi_g
      have hzero : IsZero (K.cycles N) := by
        simpa only [S, _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex, sub_add_cancel] using IsZero.of_epi S.g hsource
      simpa using _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.of_isZero (K.cycles N) hzero
  | succ m ih =>
      let i : ℤ := N + (m : ℤ)
      let S := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex K i
      have hS : S.ShortExact :=
        _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex_shortExact K i (hK (i + 1) (by dsimp [i]; omega))
      let : S.X₁.IsFlasque := ih (by omega)
      let : S.X₂.IsFlasque := hflasque i
      have htarget : S.X₃.IsFlasque := of_shortExact_of_isFlasque₁₂ hS
      simpa only [Nat.cast_succ, i, S, _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.cyclesShortComplex, add_assoc] using htarget

/-- 直至指定的正合性上界，各次循环层均为松层，
包括严格起始次数以下的零层。 -/
lemma cycles_isFlasque_of_exact_le (N M : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ i, i ≤ M → K.ExactAt i) (hflasque : ∀ i, (K.X i).IsFlasque)
    (i : ℤ) (hi : i ≤ M) : (K.cycles i).IsFlasque := by
  by_cases hiN : i < N
  · exact _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.of_isZero _ (IsZero.of_mono (K.iCycles i) (K.isZero_of_isStrictlyGE N i hiN))
  · let m := (i - N).toNat
    have hm : i = N + (m : ℤ) := by
      dsimp [m]
      omega
    rw [hm]
    exact cycles_isFlasque_add_nat_of_exact_le K N M hK hflasque m (by omega)

end BoundedBelowComplex
end IsFlasque
end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueLowerVanishing
