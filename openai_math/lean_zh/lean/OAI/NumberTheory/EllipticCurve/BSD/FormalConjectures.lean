module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures.Definitions
import OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures.Period
import OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures.Tamagawa
import all OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation
import OAI.NumberTheory.EllipticCurve.TateShafarevich.ContinuousComparison
import OAI.Analysis.Meromorphic.TrailingCoefficient

/-!
# Formal Conjectures 表述下 ℚ 上的强 BSD 猜想

将高度极限极化，可恢复自由 Mordell–Weil 格
上的配对。利用两个 Sha 定义之间的比较，同时处理
有限性和首项系数公式中的群阶。
-/

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Affine

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

private theorem pairing_eq {E : Affine ℚ} {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (P Q : E.Point) :
    P.neronTatePairing Q = b (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) := by
  have ht (X : E.Point) :
      X.canonicalHeight = b (Submodule.Quotient.mk X) (Submodule.Quotient.mk X) :=
    (hb.2 X).limUnder_eq
  simp only [Point.neronTatePairing, ht, Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
  rw [hb.1 (Submodule.Quotient.mk Q) (Submodule.Quotient.mk P)]
  ring

theorem regulator_eq (E : Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point] :
    Point.regulator E = (ec E).regulator := by
  obtain ⟨b, hb, _⟩ := exists_pairing E
  let e := Module.finBasis ℤ (MordellWeilLattice E)
  have he : Point.neronTateMatrix (W := E) (Quotient.out ∘ e) =
      Matrix.of (fun i j => b (e i) (e j)) := by
    ext i j
    change Point.neronTatePairing (Quotient.out (e i)) (Quotient.out (e j)) = _
    rw [pairing_eq hb, Submodule.Quotient.mk_out, Submodule.Quotient.mk_out]
    rfl
  rw [Point.regulator, he, determinant E hb e, abs_of_pos (ec E).regulator_pos]

end OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures

namespace WeierstrassCurve.Affine.Rat

open OAI.NumberTheory.EllipticCurve OAI.NumberTheory.EllipticCurve.BSD
open FormalConjectures TateShafarevich

/-- ℚ 上的强 Birch–Swinnerton-Dyer 猜想。 -/
public theorem strongBSD (E : Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point] :
    NumberField.StrongBSD E := by
  obtain ⟨_, _, fin, _, _, ⟨C, m⟩, _, _, ⟨L, hL, _⟩, h⟩ := strong_bsd E
  have rank := (h L hL).1
  have coeff := minimal_value E hL C m
  dsimp only at coeff
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, hL.2⟩, ?_,
    (equivLocallyTrivialClasses E).finite_iff.mpr fin, ?_⟩
  · rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, rank, ENat.map_natCast]
    rfl
  · rw [OAI.Analysis.Meromorphic.trailingCoeff_eq_iteratedDeriv_div_factorial
      (hL.1.analyticAt 1) rank, coeff, NumberField.bsdQuotient, period_eq E C m, regulator_eq,
      card_tateShafarevich_eq, tamagawaProduct_eq,
      _root_.NumberField.discr_rat, Int.cast_one, abs_one, Real.sqrt_one, one_mul,
      ← Submodule.torsion_int]
    rw [div_mul_eq_mul_div]
    rfl

end WeierstrassCurve.Affine.Rat
