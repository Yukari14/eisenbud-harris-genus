import Castelnuovo.QFinal
import Castelnuovo.GThreeProd
import Castelnuovo.GHighMain
import Castelnuovo.GNumAxioms

/-!
# Axiom audit: Theorem Q and the genus manuscript

Main results of the formalization of the manuscripts *Quadrics through symmetric point sets and
curves of small degree* (Theorem Q) and *Curves of almost maximal genus: the conjecture of
Eisenbud and Harris* (§3 Veronese step, §4 generic case, numerics). `GNumAxioms` prints the
axioms of every numerical lemma.
-/

-- Theorem Q (core): `Standing + CubicGen + Isolated ⟹ False`, and its three main steps.
#print axioms Castelnuovo.Q.Setting.theoremQ_core'
#print axioms Castelnuovo.Q.Setting.tangentMain
#print axioms Castelnuovo.Q.Setting.secondOrder
#print axioms Castelnuovo.Q.Setting.sixBound
#print axioms Castelnuovo.Q.Setting.false_of_all
#print axioms Castelnuovo.Q.finrank_van_of_alt
-- Genus manuscript, §4: the enlargement and the hand-off to Theorem Q.
#print axioms Castelnuovo.GThree.enlarge
#print axioms Castelnuovo.GThree.product_bound
#print axioms Castelnuovo.GThree.enlarge_Q
-- Genus manuscript, §3: the Veronese step and the input of Theorem Q.
#print axioms Castelnuovo.GHigh.QInput.toSetting
#print axioms Castelnuovo.GHigh.high_ordinary_Q
#print axioms Castelnuovo.GHigh.high_last_Q
-- Genus manuscript: main numerical statements.
#print axioms Castelnuovo.GNum.castbound
#print axioms Castelnuovo.GNum.high_ordinary
#print axioms Castelnuovo.GNum.high_last
#print axioms Castelnuovo.GNum.lowdeg_main
#print axioms Castelnuovo.GNum.low_three_degree
