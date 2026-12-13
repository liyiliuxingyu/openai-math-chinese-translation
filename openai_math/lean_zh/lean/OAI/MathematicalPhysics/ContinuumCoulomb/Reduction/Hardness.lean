import OAI.MathematicalPhysics.ContinuumCoulomb.Reduction.SourceHardness
import OAI.MathematicalPhysics.ContinuumCoulomb.Reduction.OneInputHardness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
在核电荷均为一以及核电荷为二进制编码的正整数这两种情形下，
连续空间中 Coulomb 能量问题的 QMA 困难性。
-/

noncomputable section
namespace ContinuumCoulomb

theorem unit_coulomb_qmaHard : QMAHard unitCoulombCodec.encode unitCoulombPromise :=
  unit_coulomb_qmaHard_of_cmp publishedCMPHardness

theorem binary_coulomb_qmaHard : QMAHard binaryCoulombCodec.encode binaryCoulombPromise :=
  binary_coulomb_qmaHard_of_cmp publishedCMPHardness

end ContinuumCoulomb

end

end OAI
