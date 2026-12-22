import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.ModuleValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标架等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.FrameEquivalence

noncomputable section

/-! 沿开浸入的各拉回之间的同构，在环境空间中每一个包含于该开子概形的开集上都给出实际的截面线性等价。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}

def openPullbackModuleEquiv
    (e : (Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback f).obj N)
    (V : Y.Opens) (hV : V ≤ f.opensRange) : Γ(M, V) ≃ₗ[Γ(Y, V)] Γ(N, V) := by
  let α := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
    (Scheme.Modules.pushforward f).map e.hom
  let β := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V) :=
    ModuleValues.openPullbackUnit_app_isIso f M V hV
  have : IsIso (β.app V) := ModuleValues.openPullbackUnit_app_isIso f N V hV
  have : IsIso (α.app V) := by
    change IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map e.hom).app V)
    rw [Scheme.Modules.Hom.comp_app]
    infer_instance
  exact (Module.MapLocalFactor.moduleMapAppEquiv α V).trans (Module.MapLocalFactor.moduleMapAppEquiv β V).symm

theorem openPullbackModuleEquiv_apply
    (e : (Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback f).obj N)
    (V : Y.Opens) (hV : V ≤ f.opensRange) (x : Γ(M, V)) :
    openPullbackModuleEquiv f e V hV x = ModuleValues.openPullbackModuleValue f e.hom V hV x := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.FrameEquivalence
