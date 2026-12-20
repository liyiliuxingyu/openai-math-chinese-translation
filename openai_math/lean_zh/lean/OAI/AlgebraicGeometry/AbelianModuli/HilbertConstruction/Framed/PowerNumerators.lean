import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineExtension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量幂中的分子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.PowerNumerators

noncomputable section

/-!
在带标架的张量幂中显式构造分子，并在每个充分大的次数上
进行延拓。这些公式使得有限多个仿射坐标图
可以共用同一个张量幂。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L : X.Modules}

/-- 在第 n 次张量幂的诱导标架下坐标为 `b` 的截面。 -/
def framedPowerNumerator (e : Line.Bundles.structureModule X ⟶ L) (n : ℕ) (b : Γ(X, ⊤)) :
    Line.Bundles.structureModule X ⟶ TensorPower.PowerSheaf.tensorPowerModule L n :=
  (Global.Sections.structureModuleEndRingEquiv X).symm b ≫ TensorPower.Maps.tensorPowerSection e n

theorem framedPowerNumerator_coordinate (e : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    (n : ℕ) (b : Γ(X, ⊤)) :
    Frame.Coordinates.frameCoordinate (TensorPower.Maps.tensorPowerSection e n) (framedPowerNumerator e n b) = b :=
  (AffineExtension.frameCoordinate_scalar_frame (TensorPower.Maps.tensorPowerSection e n) ((Global.Sections.structureModuleEndRingEquiv X).symm b)).trans
    ((Global.Sections.structureModuleEndRingEquiv X).apply_symm_apply b)

/-- 只需消去坐标分母，显式构造的分子截面
就能在 `D(s)` 上给出所需的比。 -/
theorem framedPowerNumerator_extends (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    (n : ℕ) (b : Γ(X, ⊤)) (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤))
    (hb : (Ample.LineBundles.sectionNonvanishing s).ι.appTop b =
      ((Ample.LineBundles.sectionNonvanishing s).ι.appTop (Frame.Coordinates.frameCoordinate e s)) ^ n * r) :
    letI := Power.Nonvanishing.tensorPowerSection_pullback_isIso (Ample.LineBundles.sectionNonvanishing s).ι s n
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι (TensorPower.Maps.tensorPowerSection s n))
      (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι (framedPowerNumerator e n b)) = r := by
  let D := Ample.LineBundles.sectionNonvanishing s
  let ep := Ample.LineBundles.pullbackSection D.ι (TensorPower.Maps.tensorPowerSection e n)
  let sp := Ample.LineBundles.pullbackSection D.ι (TensorPower.Maps.tensorPowerSection s n)
  let tp := Ample.LineBundles.pullbackSection D.ι (framedPowerNumerator e n b)
  have : IsIso ep := inferInstanceAs (IsIso (Ample.LineBundles.pullbackSection D.ι (TensorPower.Maps.tensorPowerSection e n)))
  have : IsIso sp := Power.Nonvanishing.tensorPowerSection_pullback_isIso D.ι s n
  have hnum : Frame.Coordinates.frameCoordinate ep tp = D.ι.appTop b :=
    (Frame.FrameRestriction.frameCoordinate_pullback D.ι (TensorPower.Maps.tensorPowerSection e n) (framedPowerNumerator e n b)).trans
      (congrArg D.ι.appTop (framedPowerNumerator_coordinate e n b))
  have hden : Frame.Coordinates.frameCoordinate ep sp = (D.ι.appTop (Frame.Coordinates.frameCoordinate e s)) ^ n :=
    Power.FrameCoordinates.frameCoordinate_tensorPowerSection_pullback D.ι e s n
  change Frame.Coordinates.frameCoordinate sp tp = r
  apply (Frame.Coordinates.frameCoordinate_isUnit ep sp).mul_left_cancel
  exact (Frame.Coordinates.frameCoordinate_change ep sp tp).symm.trans
    (hnum.trans (hb.trans (congrArg (fun q => q * r) hden).symm))

/-- 将一个分子的系数乘以分母坐标的相应次幂，
就得到每个更高次数上的分子。 -/
theorem framedPowerNumerator_increase (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    {n m : ℕ} (b : Γ(X, ⊤)) (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤))
    (hb : (Ample.LineBundles.sectionNonvanishing s).ι.appTop b =
      ((Ample.LineBundles.sectionNonvanishing s).ι.appTop (Frame.Coordinates.frameCoordinate e s)) ^ n * r)
    (hnm : n ≤ m) :
    (Ample.LineBundles.sectionNonvanishing s).ι.appTop ((Frame.Coordinates.frameCoordinate e s) ^ (m - n) * b) =
      ((Ample.LineBundles.sectionNonvanishing s).ι.appTop (Frame.Coordinates.frameCoordinate e s)) ^ m * r := by
  let a := (Ample.LineBundles.sectionNonvanishing s).ι.appTop.hom
  change a ((Frame.Coordinates.frameCoordinate e s) ^ (m - n) * b) = a (Frame.Coordinates.frameCoordinate e s) ^ m * r
  rw [map_mul, map_pow]
  have hb' : a b = a (Frame.Coordinates.frameCoordinate e s) ^ n * r := hb
  rw [hb', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]

/-- 仿射情形下带标架的截面延拓在每个充分大的次数上都成立。 -/
theorem framed_affine_section_extension_eventually [IsAffine X]
    (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    ∃ (n : ℕ) (_ : 0 < n), ∀ m : ℕ, n ≤ m →
      ∃ t : Line.Bundles.structureModule X ⟶ TensorPower.PowerSheaf.tensorPowerModule L m,
        letI := Power.Nonvanishing.tensorPowerSection_pullback_isIso (Ample.LineBundles.sectionNonvanishing s).ι s m
        Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι (TensorPower.Maps.tensorPowerSection s m))
          (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t) = r := by
  obtain ⟨n, hn, b, hb⟩ := AffineLocalization.framed_nonvanishing_clear_denominator e s r
  refine ⟨n, hn, fun m hnm => ⟨framedPowerNumerator e m ((Frame.Coordinates.frameCoordinate e s) ^ (m - n) * b), ?_⟩⟩
  exact framedPowerNumerator_extends e s m _ r (framedPowerNumerator_increase e s b r hb hnm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.PowerNumerators
