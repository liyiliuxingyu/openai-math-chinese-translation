"""对第 221 篇中若干常数作精确有理数核算。输入参数依照正文式 eq:constants 手工录入。
本脚本只检查列出的算术关系，不验证随机算法或定理的证明。
"""
from fractions import Fraction

def verify():
    def pow2(a):
        return Fraction(2) ** a

    B, kappa, t, eta, gamma = (pow2(a) for a in (32, 100, -140, -12, -16))
    delta = pow2(-26)
    p_observed = Fraction(1, 4) + Fraction(3, 4)*t
    checks = {
        "eq:constants.gamma": eta/16 == gamma,
        # 在已给出的闭式中以 1 代替 ln(2)，得到更大的有理数上界。
        "eq:dyadic-exit.upper": pow2(-11)*(14+1) < Fraction(1, 2),
        "p_O": 1-(1-Fraction(1, 4))*(1-t) == p_observed <= Fraction(1, 2),
        "eq:residual-tail.exponent": delta-Fraction(100000, kappa) >= pow2(-27),
        "eq:residual-tail.threshold": pow2(-27)*kappa == pow2(73) > 26,
        "eq:rank-transfer.error": 1/kappa + 2*delta <= pow2(-23),
        "eq:error-constant.thinning": t*kappa == pow2(-40),
        "eq:error-constant.fraction": (1+t*kappa)/(B-1) < pow2(-30),
        "eq:error-constant.sum": pow2(-23)+t*kappa+(1+t*kappa)/(B-1) < pow2(-21),
        "eq:main-branch-guarantee.slack": gamma/4-pow2(-21) == 7*pow2(-21) >= gamma/8,
        "maximum-branch": 1/(64*kappa) > t*gamma/(32*kappa),
        "fixed-vector.factor": t*gamma/(32*kappa*B) == pow2(-293),
        "secretary.p_main": 1-(1-Fraction(1, 2))*(1-Fraction(1, 4))*(1-t) == Fraction(5, 8)+3*pow2(-143),
    }
    failed = [name for name, ok in checks.items() if not ok]
    if failed:
        raise ArithmeticError(failed)
    return checks

if __name__ == "__main__":
    print(f"第 221 篇有理数算术关系通过 {len(verify())} 项。")
