import OAI.Computability.VPVNP.Separation
import OAI.Computability.VPVNP.Valiant.Project
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 二输入门模型下的精确计算类 VP 和 VNP -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Standalone

universe u

/-- 在每一个域上，这两个非一致复杂性类都不相同。 -/
theorem vp_ne_vnp (F : Type u) [Field F] :
    (Valiant.Project.IsVP : Valiant.Project.Family F (fun n => Fin n × Bool) → Prop) ≠
      Valiant.Project.IsVNP := by
  intro same
  apply VPVNP.vp_ne_vnp F
  funext f
  apply propext
  exact (Valiant.Project.isVP_iff f).symm.trans ((Iff.of_eq (congrFun same f)).trans
    (Valiant.Project.isVNP_iff f))

end Standalone

end VPVNP
end Computability
end OAI
