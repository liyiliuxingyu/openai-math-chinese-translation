import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafSummands
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Kernels
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 幂等元所确定的层的拟凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafQuasicoherence

noncomputable section

/-! 把拟凝聚层的幂等直和项显式地认同为恒等映射与投影之差的核，便可知该直和项本身也拟凝聚。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M : X.Modules}

def idempotentSheafKernelIso (p : End M) : IdempotentSheafSummands.idempotentSheafSummand p ≅ kernel ((1 : End M) - p) :=
  (Preadditive.isLimitKernelForkOfFork (equalizerIsEqualizer (𝟙 M) p)).conePointUniqueUpToIso
    (limit.isLimit (parallelPair ((1 : End M) - p) 0))

theorem idempotentSheafSummand_quasicoherent [M.IsQuasicoherent] (p : End M) :
    (IdempotentSheafSummands.idempotentSheafSummand p).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (idempotentSheafKernelIso p).symm (Quasicoherent.Kernels.module_quasicoherent_kernel ((1 : End M) - p))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafQuasicoherence
