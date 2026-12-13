import OAI.Dynamics.SmoothObstruction.Counting
import OAI.Dynamics.SmoothObstruction.BoundaryDensity
import OAI.Dynamics.SmoothObstruction.Obstruction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

section

namespace SmoothObstruction
open Set Metric Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal

variable {d : ℕ} {M : Type} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M] [Nonempty M]

theorem euclidean_switching [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M]
    (μ : ProbabilityMeasure M) (hμ : SmoothPositiveDensity (𝓡 d) (μ : Measure M))
    (S : Diffeomorph (𝓡 d) (𝓡 d) M M ∞)
    (hS : MeasurePreserving S (μ : Measure M) (μ : Measure M)) :
    SmoothSwitching (μ : Measure M) S S.symm := by
  have hr : range (𝓡 d)=univ := by ext x; simp
  apply ManifoldCoordinates.switching_from_gauges (𝓡 d) (by rw [hr]; exact isClosed_univ) μ hμ S hS
  intro ι inst a K hK hKU
  refine ⟨0,le_rfl,?_⟩
  intro r hr₀
  refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
  intro i x hx hxW
  rw [hr,interior_univ]
  exact subset_univ _

theorem halfspace_switching [NeZero d] [ChartedSpace (EuclideanHalfSpace d) M]
    [IsManifold (𝓡∂ d) ∞ M]
    (μ : ProbabilityMeasure M) (hμ : SmoothPositiveDensity (𝓡∂ d) (μ : Measure M))
    (S : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M ∞)
    (hS : MeasurePreserving S (μ : Measure M) (μ : Measure M)) :
    SmoothSwitching (μ : Measure M) S S.symm := by
  have hr : IsClosed (range (𝓡∂ d)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact isClosed_le continuous_const (by fun_prop)
  apply ManifoldCoordinates.switching_from_gauges (𝓡∂ d) hr μ hμ S hS
  intro ι inst a K hK hKU
  obtain ⟨C,hC,hcol⟩ := ChartDensity.global_halfspace_collar (μ : Measure M) hμ a K hK hKU
  exact ⟨C,hC.le,hcol⟩
end SmoothObstruction

namespace SmoothObstruction
open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
open WordHierarchy

/-- 在任何有限维数下都不存在具有光滑正密度的闭流形模型。
切换论证中所用的相容度量由给定拓扑选出，
对模型既不附加度量假设，也不要求可定向。 -/
theorem no_euclidean_model (μ : Measure Extension) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (d : ℕ) :
    ¬ HasModelWith μ T (𝓡 d) := by
  classical
  rintro ⟨M,top,meas,borel,t2,ct,compact,chart,manifold,ν,prob,S,hν,hS,hc⟩
  let : TopologicalSpace M := top
  let : MeasurableSpace M := meas
  let : BorelSpace M := borel
  let : T2Space M := t2
  let : SecondCountableTopology M := ct
  let : CompactSpace M := compact
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) M := chart
  let : IsManifold (𝓡 d) ∞ M := manifold
  let : IsProbabilityMeasure ν := prob
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : Nonempty M := nonempty_of_isProbabilityMeasure ν
  have hswitch := euclidean_switching (⟨ν,prob⟩ : ProbabilityMeasure M) hν S hS
  have hSi : MeasurePreserving S.symm ν ν :=
    MeasurePreserving.symm S.toHomeomorph.toMeasurableEquiv hS
  obtain ⟨r,hr,B,hB,hBc,hBf,hBi,hforward,hinverse⟩ :=
    ConullTransport.from_conjugate_bilateral μ ν T.toEquiv S.toEquiv hc
      (Classical.choice (nonempty_of_isProbabilityMeasure μ))
  exact no_switching μ hT ν S.toEquiv hS hSi r hr B hB hBc hBi hforward hswitch

/-- 对光滑带边流形，用其半空间坐标图中的实际密度也得到同一障碍。
这里同样不引入可定向性假设。 -/
theorem no_halfspace_model (μ : Measure Extension) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (d : ℕ) [NeZero d] :
    ¬ HasModelWith μ T (𝓡∂ d) := by
  classical
  rintro ⟨M,top,meas,borel,t2,ct,compact,chart,manifold,ν,prob,S,hν,hS,hc⟩
  let : TopologicalSpace M := top
  let : MeasurableSpace M := meas
  let : BorelSpace M := borel
  let : T2Space M := t2
  let : SecondCountableTopology M := ct
  let : CompactSpace M := compact
  let : ChartedSpace (EuclideanHalfSpace d) M := chart
  let : IsManifold (𝓡∂ d) ∞ M := manifold
  let : IsProbabilityMeasure ν := prob
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : Nonempty M := nonempty_of_isProbabilityMeasure ν
  have hswitch := halfspace_switching (⟨ν,prob⟩ : ProbabilityMeasure M) hν S hS
  have hSi : MeasurePreserving S.symm ν ν :=
    MeasurePreserving.symm S.toHomeomorph.toMeasurableEquiv hS
  obtain ⟨r,hr,B,hB,hBc,hBf,hBi,hforward,hinverse⟩ :=
    ConullTransport.from_conjugate_bilateral μ ν T.toEquiv S.toEquiv hc
      (Classical.choice (nonempty_of_isProbabilityMeasure μ))
  exact no_switching μ hT ν S.toEquiv hS hSi r hr B hB hBc hBi hforward hswitch

/-- 相位扩张上的移位及其逆映射关于原有的乘积 σ 代数
均可测，这与相容度量的选取无关。 -/
lemma measurable_word_inverse : Measurable (T.symm : Extension → Extension) := by
  apply Measurable.subtype_mk
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr (fun t =>
      ((measurable_pi_apply (t-1)).comp measurable_fst).comp measurable_subtype_coe)
  · exact measurable_pi_iff.mpr (fun i =>
      (measurable_of_countable (fun a : ZMod (WordParameters.length 40000 i) => a-1)).comp
        (measurable_phase i))

noncomputable def wordMeasurableEquiv : Extension ≃ᵐ Extension where
  toEquiv := T.toEquiv
  measurable_toFun := measurable_T
  measurable_invFun := measurable_word_inverse

/-- 标准无原子概率空间上的一个遍历可逆变换，其 KS 熵有限，
但即使允许忽略不变零测集，也不存在具有光滑严格正密度的
紧致有限维光滑模型。 -/
theorem main :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (T : X ≃ᵐ X),
      StandardNonatomic μ ∧ Ergodic T μ ∧ FiniteKSEntropy μ T ∧
        ¬ HasSmoothPositiveVolumeModel μ T := by
  classical
  obtain ⟨μ,hstd,herg,hent⟩ := actual_system
  refine ⟨Extension,inferInstance,(μ : Measure Extension),inferInstance,
    wordMeasurableEquiv,hstd,herg,hent,?_⟩
  rintro (⟨d,hmodel⟩ | ⟨d,hd,hmodel⟩)
  · exact no_euclidean_model (μ : Measure Extension) herg.toMeasurePreserving d hmodel
  · let : NeZero d := hd
    exact no_halfspace_model (μ : Measure Extension) herg.toMeasurePreserving d hmodel
end SmoothObstruction

end

end OAI
