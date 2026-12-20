import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TraceRetraction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.StructureTrace
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的迹 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 当满水平结构的水平数可逆时，阿贝尔概形上的任一线丛都具有沿相应倍乘态射的迹收缩。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_lineBundleUnit_splitMono
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g S) (level : A.FullLevel N) (hN : IsUnit (N : Γ(S, ⊤)))
    (L : Line.Bundles.LineBundle A.scheme.left) :
    IsSplitMono ((Scheme.Modules.pullbackPushforwardAdjunction (A.multiplication N).left).unit.app
      L.sheaf) :=
  LineBundle.TraceRetraction.lineBundle_pullbackUnit_splitMono_of_structureUnit_splitMono (A.multiplication N).left L
    (A.fullLevel_multiplication_structureUnit_splitMono level hN)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
