import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverSheaf
import Mathlib.AlgebraicGeometry.PullbackCarrier
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 覆盖的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.CoverPullbacks

noncomputable section

/-! 切片范畴中开覆盖各映射的拉回仍为开浸入，并且合起来仍构成覆盖。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {T V : Over S} (f : V ⟶ T) (C : Scheme.OpenCover.{u} T.left)

/-- 测试概形范畴中覆盖映射的拉回所带的投影。 -/
def overCoverPullbackMap (i : C.I₀) : pullback f (Embedded.FamilyOpenCover.overOpenCoverMap T C i) ⟶ V :=
  pullback.fst _ _

theorem overCoverPullback_isPullback (i : C.I₀) :
    IsPullback (overCoverPullbackMap f C i).left
      (pullback.snd f (Embedded.FamilyOpenCover.overOpenCoverMap T C i)).left f.left (C.f i) :=
  (IsPullback.of_hasPullback f (Embedded.FamilyOpenCover.overOpenCoverMap T C i)).map (Over.forget S)

instance overCoverPullbackMap_open (i : C.I₀) : IsOpenImmersion (overCoverPullbackMap f C i).left :=
  MorphismProperty.of_isPullback (overCoverPullback_isPullback f C i).flip (C.map_prop i)

/-- 拉回后得到的测试概形映射合起来覆盖新基底。 -/
theorem overCoverPullback_covers : ∀ x : V.left, ∃ i y, (overCoverPullbackMap f C i).left y = x := by
  intro x
  obtain ⟨i, y, hy⟩ := C.exists_eq (f.left x)
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback
    (overCoverPullback_isPullback f C i) x y hy.symm
  exact ⟨i, z, hz⟩

/-- 每个拉回后的覆盖映射都属于原覆盖所生成的筛的拉回。 -/
theorem overCoverPullback_mem (i : C.I₀) :
    (Sieve.ofArrows (Embedded.FamilyOpenCover.overOpenCoverObject T C) (Embedded.FamilyOpenCover.overOpenCoverMap T C)).pullback f
      (overCoverPullbackMap f C i) := by
  change Sieve.ofArrows (Embedded.FamilyOpenCover.overOpenCoverObject T C) (Embedded.FamilyOpenCover.overOpenCoverMap T C)
    (pullback.fst f (Embedded.FamilyOpenCover.overOpenCoverMap T C i) ≫ f)
  rw [pullback.condition]
  exact (Sieve.ofArrows (Embedded.FamilyOpenCover.overOpenCoverObject T C) (Embedded.FamilyOpenCover.overOpenCoverMap T C)).downward_closed
    (Sieve.ofArrows_mk _ _ i) (pullback.snd f (Embedded.FamilyOpenCover.overOpenCoverMap T C i))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.CoverPullbacks
