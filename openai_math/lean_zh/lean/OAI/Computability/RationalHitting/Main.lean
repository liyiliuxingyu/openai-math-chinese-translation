import OAI.Computability.RationalHitting.OutputComputation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace RationalHitting.ExecutableGenerator
open StackLanguage

/-- 一个固定的有限栈程序以实际的一元编码为输入，精确计算出规范列表，
其全部实际栈操作的总步数由一个固定的多项式所界定。 -/
theorem stack_implementation : StackImplementation := by
  obtain ⟨p⟩ := Runtime.raw_feasible
  let f : p.Registers → Fin (Fintype.card p.Registers+1) :=
    fun a => (Fintype.equivFin p.Registers a).castSucc
  have hf : Function.Injective f := by
    intro a b h
    apply (Fintype.equivFin p.Registers).injective
    exact Fin.castSucc_inj.mp h
  obtain ⟨C,k,hC,hk,hbound⟩ := (p.bound.comp (TimeBound.variable+1)).growth
  refine ⟨Fintype.card p.Registers,p.program.rename f,f p.input,f p.output,C,k,hC,hk,?_⟩
  intro n s hn hs
  obtain ⟨t,ht,he⟩ := p.correct (n,s)
  refine ⟨t,?_,?_⟩
  · have hb := hbound (n+s+1) (by omega)
    simp only [TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
      TimeBound.eval_numeral] at hb
    have hlen : (unaryWord n s).length+1=n+s+1+1 := by simp [unaryWord];omega
    have ht' : t≤p.bound.eval ((unaryWord n s).length+1) := ht
    rw [hlen] at ht'
    exact ht'.trans hb
  · have hh := he.rename_single f hf
    simpa only [single,Function.comp_apply,id_eq] using hh

/-- 将上述一致的栈实现编译为有限状态机。 -/

theorem implementation : Implementation := implementation_of_stack stack_implementation

end RationalHitting.ExecutableGenerator

namespace RationalHitting

/-- 一个有理命中列表，保留每一次求逆的定义域，取值可逆，
采用有理数的规范二进制编码输出，并可由确定型有限状态
图灵机在多项式时间内生成。 -/
theorem main : MainStatement :=
  ExecutableGenerator.main_of_implementation ExecutableGenerator.implementation

end RationalHitting

end OAI
