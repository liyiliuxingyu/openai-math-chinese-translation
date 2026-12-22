import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.OpenModuleCech
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 对象的下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.ObjectDescent.OpenModuleObjectDescent

noncomputable section

/-! 原生模层对象的有效 Zariski 下降。局部模
通过开浸入的直像延拓，实际的原生下降映射给出
匹配截面对象及其局部恢复。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Geometric.KernelLinearization
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.ModuleDescentRecovery.NativeModuleDescentRecovery

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
  (D : Picard.PoincareBundle.Geometric.KernelLinearization.modulePullbacks.DescentData (fun i => (U i).ι))

abbrev extension (i : ι) : X.Modules := (Scheme.Modules.pushforward (U i).ι).obj (D.obj i)

def restrictionRecovery (i : ι) : (extension U D i).restrict (U i).ι ≅ D.obj i :=
  (asIso (Scheme.Modules.restrictAdjunction (U i).ι).counit).app
    (show (U i).toScheme.Modules from D.obj i)

def nativeRecovery (i : ι) : (Scheme.Modules.pullback (U i).ι).obj (extension U D i) ≅ D.obj i :=
  (Scheme.Modules.restrictFunctorIsoPullback (U i).ι).symm.app (extension U D i) ≪≫
    restrictionRecovery U D i

def cech : OpenPullback.CechObjectDescent.OpenPullbackCechIsos U (extension U D) :=
  Intrinsic.OpenModuleCech.IntrinsicOpenModuleCech.cech U D (extension U D) (nativeRecovery U D)

/-- 实际粘合所得的模就是匹配截面层。 -/
def module : X.Modules := (cech U D).transitions.moduleSheaf

def module_recovery (i : ι) : (Scheme.Modules.pullback (U i).ι).obj (module U D) ≅ D.obj i :=
  (Scheme.Modules.restrictFunctorIsoPullback (U i).ι).symm.app (module U D) ≪≫
    (cech U D).transitions.recoveryIso i ≪≫ restrictionRecovery U D i

variable (hU : ∀ x : X, ∃ i, x ∈ U i)
  (hD : ∀ i, Picard.PoincareBundle.Line.Bundles.IsLine (D.obj i))

/-- 给定的每个局部对象都保留为原来的线丛本身。 -/
def localLine (i : ι) : Line.Bundles.LineBundle (U i).toScheme := ⟨D.obj i, hD i⟩

/-- 在任意 Zariski 开覆盖上，原生的线丛下降数据都是有效的。
这里没有使用诺特性或既约性假设。 -/
def lineBundle : Line.Bundles.LineBundle X :=
  (cech U D).lineBundle hU (localLine U D hD) (restrictionRecovery U D)

def lineBundle_recovery (i : ι) :
    ((OpenModuleObjectDescent.lineBundle U D hU hD).pullback (U i).ι).sheaf ≅ D.obj i :=
  (cech U D).lineBundle_recovery hU (localLine U D hD) (restrictionRecovery U D) i

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.ObjectDescent.OpenModuleObjectDescent
