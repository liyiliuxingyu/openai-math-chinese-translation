import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.HomLocalSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 测试基底上的筛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.TestBaseSieve

noncomputable section

/-! 测试概形上的筛在沿恒等映射作基变换所得的概形上诱导一个覆盖筛。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (T : Over S)

def testBaseArrow (U : Over T.left) : (Over.map T.hom).obj U ⟶ T := Over.homMk U.hom rfl

theorem sliceBaseChangeSieve_mem_testBaseArrow (R : Sieve T) {U : Over T.left}
    (f : U ⟶ Over.mk (𝟙 T.left)) (hf : Module.HomLocalSheaf.sliceBaseChangeSieve T R f) :
    R (testBaseArrow T U) := by
  change (Sieve.overEquiv T R) f.left at hf
  have he : f.left = U.hom := (Category.comp_id f.left).symm.trans f.w
  have hf' : (Sieve.overEquiv T R) U.hom := he ▸ hf
  exact (Sieve.overEquiv_iff _ _).mp hf'

theorem sliceBaseChangeSieve_mem (J : GrothendieckTopology Scheme.{u}) (R : Sieve T)
    (hR : R ∈ (J.over S) T) :
    Module.HomLocalSheaf.sliceBaseChangeSieve T R ∈ (J.over T.left) (Over.mk (𝟙 T.left)) :=
  J.overEquiv_symm_mem_over _ _ hR

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.TestBaseSieve
