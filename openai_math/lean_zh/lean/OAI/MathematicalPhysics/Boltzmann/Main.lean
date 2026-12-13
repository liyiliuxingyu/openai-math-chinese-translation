import OAI.MathematicalPhysics.Boltzmann.UnconditionalMainProof
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 周期性硬球 Boltzmann 方程解的非唯一性

精确的主命题给出同一份速度支撑有界的初始数据所对应的两个不同的全局
重整化解，二者均满足局部质量守恒、总动量守恒、能量不等式与
熵耗散不等式，且在初始时段具有 L1 强连续性，碰撞项可积。
-/
namespace BoltzmannNonuniqueness

theorem nonuniqueness :
    ∃ f₀ : Density, BoundedVelocitySupport f₀ ∧
      ∃ (F G : Evolution) (T : ℝ), AdmissibleGlobal f₀ F ∧ AdmissibleGlobal f₀ G ∧
        StrongEarly T F ∧ StrongEarly T G ∧
        ∃ t ∈ Set.Icc 0 T, ¬(F t =ᵐ[MeasureTheory.volume] G t) :=
  nonuniqueness_proved

end BoltzmannNonuniqueness

end OAI
