import Castelnuovo.QAssemble
import Castelnuovo.QSecMain
/-!
# Theorem Q: the linear-algebra core, assembled

A minimal counterexample (`Standing`) with cubic generation (§5, `CubicGen`) and isolated
marked points (`Isolated`, from Lemma s6-isolated) does not exist.
-/
namespace Castelnuovo.Q

theorem Setting.theoremQ_core' {L Γ : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Fintype Γ] [DecidableEq Γ] (S : Setting L Γ) (h : S.Standing) (hC : S.CubicGen)
    (hI : S.Isolated) : False :=
  S.theoremQ_core h hC hI (S.secondOrder h)

end Castelnuovo.Q

#print axioms Castelnuovo.Q.Setting.theoremQ_core'
