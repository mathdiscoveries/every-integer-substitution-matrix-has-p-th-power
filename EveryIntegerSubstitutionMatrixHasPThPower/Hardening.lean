/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningColumn
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningCharP
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningCarry
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningIntegralJet
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningTruncatedModel
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningExpLog
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningJuliaIterlog

/-!
# Companion Structural Hardening Umbrella (`EveryIntegerSubstitutionMatrixHasPThPower.Hardening`)

Pure-kernel Lean 4 formalizations of all 10 companion structural paper claims
(Lemmas 7–14 and Corollaries 15 and 21, including all three Max-Lean audit targets
`C0`, `C4`, and `C6`):

* `column_one_decides` (Lemma 7, `lem:column`)
* `restricted_derivation_general` (Lemma 8, `lem:charp`)
* `Hurwitz.hurwitz_carry_all_parts` (Lemma 9, `lem:carry`)
* `jet_divided_power_pIntegral` (Lemma 10, `lem:intexp`)
* `substMatrix_eq_exp_pIntegral` (Lemma 11, `lem:jet`)
* `truncatedHurwitz_ringEquiv` (Lemma 12, `lem:iso`)
* `subst_delta_agree_mod_weight` (Lemma 13, `lem:weight`)
* `exp_log_unitriangular_criterion` (Lemma 14 / C0, `lem:criterion`)
* `juliaSeries_padic_criterion` (Corollary 15 / C4, `cor:julia`)
* `stirling_iterlog_unique_and_first_pole` (Corollary 21 / C6, `cor:iterlog`)
-/
