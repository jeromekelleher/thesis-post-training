"""Index the three thesis chapters with DeepMind's pinned outliner and the thesis macros."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from batch_manifests import batch_manifests

ROOT = Path(__file__).resolve().parents[1]
PIN = "6fbdced1be1cb1154052f19f5ca64052e32dc819"
SCRIPT_SHA = "cccd1db45c486210f058d1e9a6612b5a3d7d9d8d5a3241f103af39538e61e971"
SOURCE_REVISION = "702ccf5c40e862bd862f6e86bfa2a4d9200473c3"
SOURCE_HASHES = {
    "thesis/irc/irc.tex": "cd877b8138146bafc8d8c11ba60479b81130548b9e2f60ecd0043fcff78cfd9b",
    "thesis/girc/girc.tex": "94dd67696b643185586fc3dfdce5a77e5622d02e56a50e668dd9a9c14c3de85b",
    "thesis/gap/gap.tex": "21058be116440e51114c2bfc06a3be1fb9f4ad13b03fcf2d102c86d2a22455e3",
    "thesis/definitions.tex": "7244f6804fa3c0f606247e7d0cbcd0ced81610a2fa0f14807180fac4d6028ac6",
}
CUSTOM = ("lineFrequencyLemma", "twoLineFrequencyLemma", "totalReadsTheorem", "totalWritesTheorem")
REFERENCE = re.compile(r"\\(?:[A-Za-z]*Ref|ref|eqref)\{([^}]+)\}")
# Additional source targets that do not have their own statement environment.
TABLE = [
    ("distinct", 1139, 1141), ("rogers-ramanujan-1", 1144, 1146),
    ("rogers-ramanujan-2", 1147, 1149), ("even-no-repeat", 1152, 1155),
    ("odd-no-repeat", 1158, 1160), ("gollnitz-gordon-1", 1163, 1165),
    ("gollnitz-gordon-2", 1166, 1168), ("gollnitz-1", 1171, 1173),
    ("gollnitz-2", 1174, 1176), ("schur-1", 1179, 1183),
    ("schur-2", 1184, 1187), ("alladi", 1189, 1195), ("gollnitz-big", 1198, 1201),
]
EXAMPLES = [
    ("unrestricted-compositions", 451, 469), ("unrestricted-partitions", 471, 509),
    ("distinct-parts", 510, 551), ("rogers-ramanujan", 552, 617),
    ("gollnitz-gordon", 618, 661), ("schur", 662, 666),
    ("gollnitz", 667, 672), ("multiplicative", 730, 795),
]
# Links describe which part of each source item has a checked Lean counterpart.
FORMAL = {
    "example/unrestricted-compositions": ["Thesis.Examples.unrestricted_iff", "Thesis.Examples.unrestrictedEquiv_blocks", "Thesis.Examples.unrestricted_count", "Thesis.Examples.unrestrictedEquiv", "Thesis.Examples.unrestricted_feasible"],
    "example/unrestricted-partitions": ["Thesis.Examples.partitions_iff", "Thesis.Examples.partitions_five", "Thesis.Examples.partitionsEquiv", "Thesis.Examples.partitions_feasible", "Thesis.Examples.partitionsEquiv_parts", "Thesis.Examples.partitionsEquiv_symm_val"],
    "example/distinct-parts": ["Thesis.Examples.distinct_iff", "Thesis.Examples.distinct_eight", "Thesis.Examples.distinctEquiv", "Thesis.Examples.distinct_feasible", "Thesis.Examples.distinctEquiv_parts"],
    "example/rogers-ramanujan": ["Thesis.Examples.rogersRamanujan_iff", "Thesis.Examples.rogersRamanujan_twelve", "Thesis.Examples.rogersRamanujanEquiv", "Thesis.Examples.rogersRamanujan_feasible_twelve", "Thesis.Examples.rogersRamanujanEquiv_parts"],
    "example/gollnitz-gordon": ["Thesis.Examples.gollnitzGordon_iff", "Thesis.Examples.gollnitzGordon_printed_feasibility", "Thesis.Examples.gollnitzGordon_thirteen", "Thesis.Examples.gollnitzGordonEquiv", "Thesis.Examples.gollnitzGordon_feasible", "Thesis.Examples.gollnitzGordonEquiv_parts"],
    "example/schur": ["Thesis.Examples.schur_iff", "Thesis.Examples.schur_feasible", "Thesis.Examples.schurEquiv", "Thesis.Examples.schur_nondecreasing", "Thesis.Examples.schurEquiv_parts"],
    "example/gollnitz": ["Thesis.Examples.gollnitz_iff", "Thesis.Examples.gollnitz_twelve", "Thesis.Examples.gollnitzEquiv", "Thesis.Examples.gollnitz_feasible", "Thesis.Examples.gollnitzEquiv_parts", "Thesis.Examples.gollnitz_gap_only_partition", "Thesis.Examples.gollnitz_no_initial_bound"],
    "example/multiplicative": ["Thesis.Examples.strictRatio_iff", "Thesis.Examples.printedRatio_represents_iff", "Thesis.Examples.three_halves_witness", "Thesis.Examples.golden_sixteen", "Thesis.Examples.multiple_iff", "Thesis.Examples.strictRatioEquiv", "Thesis.Examples.multipleEquiv", "Thesis.Examples.printedRatio_eriksson", "Thesis.Examples.golden_feasible_sixteen", "Thesis.Examples.printedRatio_nondecreasing", "Thesis.Examples.printedRatio_class_iff", "Thesis.Examples.printed_golden_sixteen", "Thesis.Examples.strictRatioEquiv_parts", "Thesis.Examples.multipleEquiv_parts"],
    "tab-enumerative-dualities/distinct": ["Thesis.Examples.distinct_row"],
    "tab-enumerative-dualities/rogers-ramanujan-1": ["Thesis.Examples.rogersRamanujan_first_at", "Thesis.Examples.rogersRamanujan_first_row_iff", "Thesis.Examples.rogersRamanujan_first", "Thesis.Examples.rogersRamanujan_first_row"],
    "tab-enumerative-dualities/rogers-ramanujan-2": ["Thesis.Examples.rogersRamanujan_second_at", "Thesis.Examples.rogersRamanujan_second_row_iff", "Thesis.Examples.rogersRamanujan_second", "Thesis.Examples.rogersRamanujan_second_row"],
    "tab-enumerative-dualities/gollnitz-big": ["Thesis.Examples.gollnitz_lhs", "Thesis.Examples.gollnitz_row_iff", "Thesis.Examples.gollnitz_twelve_counts"],
    "alg-rec-asc": ["Thesis.RecAsc.correct", "Thesis.RecAsc.agrees_with_recGen"],
    "the-ti-alg-rec-asc": ["Thesis.RecAsc.total_invocations", "Thesis.RecAsc.first_part_matters"],
    "cor-ai-alg-rec-asc": ["Thesis.RecAsc.average_invocations"],
    "cor-alg-rec-asc-cat": ["Thesis.RecAsc.constant_amortised"],
    "alg-rec-desc": ["Thesis.RecDesc.repaired_exact", "Thesis.RecDesc.repaired_correct", "Thesis.RecDesc.printed_visits_wrong", "Thesis.RecDesc.repaired_singleton", "Thesis.RecDesc.root_omission_writes"],
    "lem-ti-alg-rec-desc-ndcf": ["Thesis.RecDesc.invocations_eq_ndcf", "Thesis.RecDesc.run_invocations"],
    "the-ti-alg-rec-desc": ["Thesis.RecDesc.total_invocations", "Thesis.RecDesc.total_invocations_one", "Thesis.RecDesc.root_omission_calls"],
    "cor-alg-rec-desc-cat": ["Thesis.RecDesc.constant_amortised"],
    "cor-ai-alg-rec-desc": ["Thesis.RecDesc.average_invocations"],
    "alg-rule-desc": ["Thesis.RuleDesc.correct", "Thesis.RuleDesc.visits_by_line"],
    "lem-freq-alg-rule-desc-k=k-1": ["Thesis.RuleDesc.freq_decrement"],
    "lem-freq-alg-rule-desc-k=k+1": ["Thesis.RuleDesc.freq_increment"],
    "the-trs-alg-rule-desc": ["Thesis.RuleDesc.total_reads"],
    "the-tws-alg-rule-desc": ["Thesis.RuleDesc.total_writes", "Thesis.RuleDesc.cost_equations"],
    "eqn-sum-pn-m-n'": ["Thesis.RuleDescSum.sum_pn_m_n_rightmost", "Thesis.RuleDescSum.transition", "Thesis.RuleDescSum.run_inner_loop"],
    "alg-accel-asc": ["Thesis.AccelAsc.correct", "Thesis.AccelAsc.comparison", "Thesis.AccelAsc.visits_by_line"],
    "lem-freq-alg-accel-asc-visit-v": ["Thesis.AccelAsc.freq_visit_nonterminal"],
    "lem-freq-alg-accel-asc-k=k-1": ["Thesis.AccelAsc.freq_decrement"],
    "lem-freq-alg-accel-asc-k=k+1": ["Thesis.AccelAsc.freq_increment"],
    "the-trs-alg-accel-asc": ["Thesis.AccelAsc.total_reads"],
    "the-tws-alg-accel-asc": ["Thesis.AccelAsc.total_writes", "Thesis.AccelAsc.cost_equations"],
    "alg-accel-desc": ["Thesis.AccelDesc.correct", "Thesis.AccelDesc.run_one", "Thesis.AccelDesc.listing_head", "Thesis.AccelDesc.iteration", "Thesis.AccelDesc.one_execution", "Thesis.AccelDesc.visits_by_line"],
    "lem-freq-alg-accel-desc-q=q-1": ["Thesis.AccelDesc.freq_decrement"],
    "lem-freq-alg-accel-desc-q=q+1-e+freq-alg-accel-desc-q=q+1-p": ["Thesis.AccelDesc.freq_increments"],
    "the-trs-alg-accel-desc": ["Thesis.AccelDesc.total_reads"],
    "the-tws-alg-accel-desc": ["Thesis.AccelDesc.total_writes", "Thesis.AccelDesc.cost_equations"],
    "tabulate-complexity": ["Thesis.Tabulate.exact_cost", "Thesis.Tabulate.quadratic_bound"],
    "def-ascending-composition": ["Thesis.PartitionTheory.isAscending_iff_isIRC"],
    "def-ascending-composition-functions": ["Thesis.PartitionTheory.AFrom_eq_C", "Thesis.PartitionTheory.A_eq_partitionCount"],
    "def-descending-composition": ["Thesis.PartitionTheory.isDescending_reverse"],
    "def-descending-composition-functions": ["Thesis.PartitionTheory.DFirst_eq_card", "Thesis.PartitionTheory.D_eq_sum"],
    "def-lexminA": ["Thesis.PartitionTheory.isMinimum_iff"],
    "def-lexsuccA": ["Thesis.PartitionTheory.isSuccessor_iff"],
    "lem-lexminA": ["Thesis.PartitionTheory.minimum_eq_lexMinA"],
    "the-lexsuccA": ["Thesis.PartitionTheory.lexsuccA"],
    "the-ak-pn": ["Thesis.PartitionTheory.ak_pn", "Thesis.PartitionTheory.ak_pn_odd"],
    "partition-count-increasing": ["Thesis.PartitionTheory.partitionCount_lt"],
    "total-ones": ["Thesis.PartitionTheory.total_ones_printed"],
    "def-terminal-ascending-compositions": ["Thesis.PartitionTheory.isTerminal_iff"],
    "def-nonterminal-ascending-compositions": ["Thesis.PartitionTheory.isNonterminal_iff"],
    "lem-mx-leq-n-implies-x-leq-n-over-m": ["Thesis.PartitionTheory.mul_le_iff_le_div"],
    "the-nac-iter": ["Thesis.PartitionTheory.nac_iter"],
    "the-ntac-iter": ["Thesis.PartitionTheory.ntac_iter"],
    "lem-x-leq-floor-n--x-m": ["Thesis.PartitionTheory.le_floor_sub_iff"],
    "lem-ascending-tail-ones": ["Thesis.PartitionTheory.ascending_tail_ones"],
    "the-ntac": ["Thesis.PartitionTheory.ntac_sub"],
    "cor-ntac": ["Thesis.PartitionTheory.cor_ntac"],
    "cor-nnac": ["Thesis.PartitionTheory.cor_nnac"],
    "alg-lexmin'": ["Thesis.LexMinPrime.run_exact"],
    "the-alg-lexmin'-correctness": ["Thesis.LexMinPrime.correct"],
    "lem-lexmin-terminal-nonterminal": ["Thesis.LexMinPrime.return_line"],
    "alg-accel-gen": ["Thesis.AccelGen.run_exact"],
    "the-alg-accel-gen-correctness": ["Thesis.AccelGen.correct"],
    "lem-freq-alg-accel-gen-visit-v": ["Thesis.AccelGen.freq_visit_nonterminal"],
    "lem-freq-alg-accel-gen-k=k-1": ["Thesis.AccelGen.freq_decrement"],
    "lem-freq-alg-accel-gen-k=k+1": ["Thesis.AccelGen.freq_increment"],
    "the-trs-alg-accel-gen": ["Thesis.AccelGen.total_reads"],
    "the-tws-alg-accel-gen": ["Thesis.AccelGen.total_writes"],
    "def-composition": ["Thesis.IRC.isIRC_iff_composition"],
    "lem-x-feasible-forward": ["Thesis.IRC.feasible_forward"],
    "lem-x-feasible-backward": ["Thesis.IRC.feasible_backward"],
    "lem-conditional-restriction-functions-nondecreasing": ["Thesis.IRC.conditional_nondecreasing"],
    "the-contiguity-of-feasible-initial-parts": ["Thesis.IRC.contiguity"],
    "cor-nondecreasing-n-feasible": ["Thesis.IRC.only_singleton"],
    "def-generate": ["Thesis.IRC.generates_iff_counts"],
    "def-terminal-compositions": ["Thesis.Terminal.mem_terminals_iff"],
    "def-nonterminal-compositions": ["Thesis.Terminal.mem_nonterminals_iff"],
    "lem-nonterminal-lexmin-two-parts": ["Thesis.Terminal.lexmin_two_parts"],
    "the-nonterminal-lexsucc": ["Thesis.Terminal.nonterminal_lexsucc"],
    "the-ntirc": ["Thesis.Terminal.T_recurrence"],
    "lem-freq-alg-rule-gen-k=k-1": ["Thesis.RuleGen.decrements_exact"],
    "lem-freq-alg-rule-gen-k=k+1": ["Thesis.RuleGen.increments_exact"],
    "the-trs-alg-rule-gen": ["Thesis.RuleGen.reads_exact"],
    "the-tws-alg-rule-gen": ["Thesis.RuleGen.writes_exact"],

    "def-lexicographic-order": ["Thesis.LexSucc.lt_iff_first_difference"],
    "def-lexsucc": ["Thesis.LexSucc.IsSuccessor", "Thesis.LexSucc.isSuccessor_unique", "Thesis.LexSucc.singleton_last"],
    "lem-a_k-1-can-be-increased": ["Thesis.LexSucc.replace_pair", "Thesis.LexSucc.penultimate_increase"],
    "the-lexsucc": ["Thesis.LexSucc.least_above", "Thesis.LexSucc.successor_of_minimum", "Thesis.LexSucc.successor_exists",
                    "Thesis.LexSucc.greedy_successor", "Thesis.LexSucc.successor?", "Thesis.LexSucc.successor_correct"],
    "alg-rule-gen": ["Thesis.RuleGen.fill", "Thesis.RuleGen.fill_refines", "Thesis.RuleGen.fill_eq_lexMin",
                     "Thesis.RuleGen.advance", "Thesis.RuleGen.advance_refines", "Thesis.RuleGen.advance_minimum",
                     "Thesis.LexSucc.advance_successor", "Thesis.RuleGen.seed", "Thesis.RuleGen.trace",
                     "Thesis.RuleGen.visits"],
    "the-alg-rule-gen-correctness": ["Thesis.RuleGen.seed_first", "Thesis.RuleGen.advance_next",
                                     "Thesis.RuleGen.trace_suffix", "Thesis.RuleGen.visits_exact", "Thesis.RuleGen.correct"],
    "def-lexmin": ["Thesis.LexMin.IsMinimum", "Thesis.LexMin.minimum_exists", "Thesis.LexMin.isMinimum_unique"],
    "the-lexmin": ["Thesis.LexMin.greedy", "Thesis.LexMin.greedy_minimum", "Thesis.LexMin.greedy_unique"],
    "alg-lexmin": ["Thesis.LexMin.loop", "Thesis.LexMin.run"],
    "the-alg-lexmin-correctness": ["Thesis.LexMin.run_eq_minimum", "Thesis.LexMin.correct"],
    "alg-tabulate": ["Thesis.Tabulate.tabulate", "Thesis.Tabulate.tabulate_correct", "Thesis.Tabulate.cell_outside"],
    "def-interpart-restriction": ["Thesis.Adjacent"],
    "def-feasible-initial-part": ["Thesis.Feasible"],
    "lem-n-feasible": ["Thesis.IRC.bounded_singleton"],
    "the-feasible-initial-parts": ["Thesis.feasible_initial_parts"],
    "the-sirc-bijection": ["Thesis.IRC.fundamental_bijection", "Thesis.IRC.fundamental_image"],
    "def-sirc": ["Thesis.IRC.Bounded", "Thesis.IRC.mem_ircs_iff"],
    "def-nirc": ["Thesis.IRC.C"],
    "the-nirc-sum": ["Thesis.IRC.C_sum"],
    "the-nirc": ["Thesis.IRC.C_eq_card", "Thesis.IRC.C_two_term", "Thesis.IRC.C_diagonal", "Thesis.IRC.C_above"],
    "alg-rec-gen": ["Thesis.RecGen.program", "Thesis.RecGen.runArray"],
    "the-rec-gen-correctness": ["Thesis.RecGen.runArray_refines", "Thesis.RecGen.correct"],
    "the-rec-gen-cat": ["Thesis.RecGen.invocation_cost", "Thesis.RecGen.exact_counts", "Thesis.RecGen.constant_amortised"],
    "alg-rule-asc": ["Thesis.RuleAsc.run_halts", "Thesis.RuleAsc.visits_sorted"],
    "the-trs-alg-rule-asc": ["Thesis.RuleAsc.line_counts"],
    "lem-freq-alg-rule-asc-k=k-1": ["Thesis.RuleAsc.line_counts"],
    "lem-freq-alg-rule-asc-k=k+1": ["Thesis.RuleAsc.line_counts"],
    "the-tws-alg-rule-asc": ["Thesis.RuleAsc.charged_writes"],
    "tab-enumerative-dualities/alladi": ["Thesis.Alladi.repaired_count", "Thesis.Examples.alladi_lhs", "Thesis.Examples.alladi_row_at"],
}


# Source-level proof dependencies inspected for this batch. These need not be the
# same as either the citation graph or Lean's transitive declaration dependencies.
DEPENDENCIES = {
    "example/unrestricted-compositions": ["the-feasible-initial-parts", "def-sirc"],
    "example/unrestricted-partitions": ["the-feasible-initial-parts", "def-sirc"],
    "example/distinct-parts": ["the-feasible-initial-parts", "def-sirc"],
    "example/rogers-ramanujan": ["the-feasible-initial-parts", "def-sirc"],
    "example/gollnitz-gordon": ["the-feasible-initial-parts", "def-sirc"],
    "example/schur": ["the-feasible-initial-parts", "def-sirc"],
    "example/gollnitz": ["the-feasible-initial-parts", "def-sirc"],
    "example/multiplicative": ["the-feasible-initial-parts", "def-sirc"],
    "tab-enumerative-dualities/distinct": ["example/distinct-parts", "def-nirc"],
    "tab-enumerative-dualities/rogers-ramanujan-1": ["example/rogers-ramanujan", "def-nirc"],
    "tab-enumerative-dualities/rogers-ramanujan-2": ["example/rogers-ramanujan", "def-nirc"],
    "tab-enumerative-dualities/gollnitz-big": ["example/gollnitz", "def-nirc"],
    "alg-rec-asc": ["alg-rec-gen"],
    "alg-rule-desc": ["def-descending-composition-functions"],
    "alg-accel-asc": ["alg-accel-gen"],
    "alg-accel-desc": ["alg-rule-desc"],
    "alg-rec-desc": ["def-descending-composition-functions"],
    "lem-freq-alg-rule-desc-k=k-1": ["alg-rule-desc"],
    "lem-freq-alg-rule-desc-k=k+1": ["alg-rule-desc"],
    "the-trs-alg-rule-desc": ["alg-rule-desc"],
    "the-tws-alg-rule-desc": ["alg-rule-desc"],
    "lem-freq-alg-accel-asc-visit-v": ["alg-accel-asc"],
    "lem-freq-alg-accel-asc-k=k-1": ["alg-accel-asc"],
    "lem-freq-alg-accel-asc-k=k+1": ["alg-accel-asc"],
    "the-trs-alg-accel-asc": ["alg-accel-asc"],
    "the-tws-alg-accel-asc": ["alg-accel-asc"],
    "lem-freq-alg-accel-desc-q=q-1": ["alg-accel-desc"],
    "lem-freq-alg-accel-desc-q=q+1-e+freq-alg-accel-desc-q=q+1-p": ["alg-accel-desc"],
    "the-trs-alg-accel-desc": ["alg-accel-desc"],
    "the-tws-alg-accel-desc": ["alg-accel-desc"],
    "the-ti-alg-rec-asc": ["alg-rec-asc"],
    "cor-ai-alg-rec-asc": ["alg-rec-asc"],
    "cor-alg-rec-asc-cat": ["alg-rec-asc"],
    "lem-ti-alg-rec-desc-ndcf": ["alg-rec-desc", "def-descending-composition-functions"],
    "the-ti-alg-rec-desc": ["lem-ti-alg-rec-desc-ndcf"],
    "cor-alg-rec-desc-cat": ["the-ti-alg-rec-desc", "partition-count-increasing"],
    "cor-ai-alg-rec-desc": ["the-ti-alg-rec-desc"],
    "eqn-sum-pn-m-n'": ["alg-rule-desc", "total-ones", "lem-freq-alg-rule-desc-k=k+1"],
    "alg-lexmin'": ["alg-lexmin"],
    "the-alg-lexmin'-correctness": ["alg-lexmin'", "the-lexmin"],
    "lem-lexmin-terminal-nonterminal": ["alg-lexmin'", "def-terminal-compositions", "def-nonterminal-compositions"],
    "alg-accel-gen": ["alg-lexmin'", "the-nonterminal-lexsucc"],
    "the-alg-accel-gen-correctness": ["alg-accel-gen", "the-nonterminal-lexsucc", "the-lexsucc", "lem-lexmin-terminal-nonterminal"],
    "lem-freq-alg-accel-gen-visit-v": ["the-alg-accel-gen-correctness", "def-nonterminal-compositions"],
    "lem-freq-alg-accel-gen-k=k-1": ["lem-freq-alg-accel-gen-visit-v", "the-alg-accel-gen-correctness"],
    "lem-freq-alg-accel-gen-k=k+1": ["lem-freq-alg-accel-gen-k=k-1"],
    "the-trs-alg-accel-gen": ["lem-freq-alg-accel-gen-k=k-1"],
    "the-tws-alg-accel-gen": ["lem-freq-alg-accel-gen-visit-v", "lem-freq-alg-accel-gen-k=k+1", "lem-freq-alg-accel-gen-k=k-1"],
    "the-nac-iter": ["the-nirc", "def-ascending-composition-functions"],
    "the-ntac-iter": ["the-ntirc", "def-terminal-ascending-compositions"],
    "def-terminal-ascending-compositions": ["def-terminal-compositions", "def-ascending-composition"],
    "def-nonterminal-ascending-compositions": ["def-nonterminal-compositions", "def-ascending-composition"],
    "lem-lexminA": ["the-lexmin", "def-lexminA"],
    "the-lexsuccA": ["the-lexsucc", "lem-lexminA"],
    "the-ntac": ["the-ntac-iter", "the-nac-iter", "lem-ascending-tail-ones"],
    "cor-ntac": ["the-ntac", "def-ascending-composition-functions"],
    "cor-nnac": ["cor-ntac", "def-nonterminal-ascending-compositions"],
    "the-ak-pn": ["lem-freq-alg-rule-asc-k=k+1", "the-lexsuccA"],
    "the-nonterminal-lexsucc": ["the-lexsucc", "lem-nonterminal-lexmin-two-parts", "def-nonterminal-compositions"],
    "the-ntirc": ["def-terminal-compositions", "the-sirc-bijection"],
    "the-contiguity-of-feasible-initial-parts": ["the-feasible-initial-parts"],
    "cor-nondecreasing-n-feasible": ["the-contiguity-of-feasible-initial-parts", "the-feasible-initial-parts"],
    "lem-freq-alg-rule-gen-k=k-1": ["the-alg-rule-gen-correctness"],
    "lem-freq-alg-rule-gen-k=k+1": ["lem-freq-alg-rule-gen-k=k-1"],
    "the-trs-alg-rule-gen": ["lem-freq-alg-rule-gen-k=k-1"],
    "the-tws-alg-rule-gen": ["lem-freq-alg-rule-gen-k=k-1", "lem-freq-alg-rule-gen-k=k+1"],

    "def-lexsucc": ["def-sirc", "def-lexicographic-order"],
    "lem-a_k-1-can-be-increased": ["def-sirc"],
    "the-lexsucc": ["def-lexsucc", "def-lexmin", "lem-a_k-1-can-be-increased", "the-lexmin"],
    "alg-rule-gen": ["the-lexsucc", "alg-lexmin"],
    "the-alg-rule-gen-correctness": ["alg-rule-gen", "def-generate", "the-alg-lexmin-correctness", "the-lexsucc"],
    "def-lexmin": ["def-sirc", "def-lexicographic-order"],
    "the-lexmin": ["def-lexmin", "the-sirc-bijection", "cor-nondecreasing-n-feasible", "lem-n-feasible"],
    "the-alg-lexmin-correctness": ["alg-lexmin", "the-lexmin"],
    "alg-tabulate": ["the-nirc", "def-nirc"],
    "tabulate-complexity": ["alg-tabulate"],
    "the-sirc-bijection": ["def-sirc", "def-interpart-restriction"],
    "the-nirc-sum": ["def-nirc", "the-sirc-bijection", "the-feasible-initial-parts"],
    "the-nirc": ["def-nirc", "the-nirc-sum", "the-feasible-initial-parts", "the-sirc-bijection", "lem-n-feasible"],
    "the-rec-gen-cat": ["alg-rec-gen", "the-rec-gen-correctness", "def-nirc"],
    "the-rec-gen-correctness": ["alg-rec-gen", "def-sirc", "def-lexicographic-order",
                                "the-sirc-bijection", "the-contiguity-of-feasible-initial-parts",
                                "cor-nondecreasing-n-feasible"],
}


def tier(key, kind, chapter):
    if kind == "TableRow":
        return "stretch"
    if kind in CUSTOM or kind == "Algorithm" and key != "alg-tabulate":
        return "hard"
    if chapter == 3 and kind != "WorkedExample" and key not in ("alg-tabulate", "tabulate-complexity", "the-nirc-sum", "the-nirc"):
        return "easy"
    if "alg-" in key or "rec-gen" in key:
        return "hard"
    return "medium"


def index(outliner):
    manifests = batch_manifests().values()
    approved = {target for manifest in manifests
                for target in manifest.get("author_review", {}).get("approved_targets", [])}
    pending = {target for manifest in manifests for target in manifest["targets"]
               if target not in manifest.get("author_review", {}).get("approved_targets", [])}
    pilot = json.loads((ROOT / "inventory/results.json").read_text())
    approved.update(row["id"] for row in pilot["results"]
                    if row["review"].startswith("Author approved"))
    coverage = {key: target["coverage"] for manifest in manifests
                for key, target in manifest["targets"].items() if "coverage" in target}
    coverage.update({row["id"]: row["coverage"] for row in pilot["results"] if "coverage" in row})
    # A later batch can finish a listing whose original batch covered a single step.
    for manifest in manifests:
        for key in manifest.get("completed_targets", []):
            coverage.pop(key, None)
    evaluation_file = ROOT / "datasets/identity-table/evaluations.jsonl"
    evaluations = {r["family"]: r for r in map(json.loads, evaluation_file.read_text().splitlines())}
    items = []
    for chapter, stem in enumerate(("irc", "girc", "gap"), 3):
        path = Path(f"thesis/{stem}/{stem}.tex")
        lines = (ROOT / path).read_text().splitlines()
        outline = json.loads(subprocess.check_output(
            [sys.executable, outliner, ROOT / path, "--json"], text=True))
        def add(key, kind, start, end, proof_end=None, refs=(), labels=()):
            span = "\n".join(lines[start-1:proof_end or end])
            refs = sorted((set(REFERENCE.findall(span)) | set(refs)) - set(labels) - {key})
            row = dict(id=key, kind=kind, chapter=chapter, file=str(path), lines=[start, end],
                       tier=tier(key, kind, chapter), candidate_refs=refs,
                       declarations=FORMAL.get(key, []),
                       status="formalized" if key in FORMAL else "indexed")
            if key in FORMAL:
                row["statement_review"] = "author approved" if key in approved else "unreviewed"
                if key in approved and key in pending:
                    row["statement_review"] = "partially approved"
            if key in DEPENDENCIES:
                row["inspected_source_dependencies"] = DEPENDENCIES[key]
            inherited = {"rogers-ramanujan-2": "rogers-ramanujan-1",
                         "gollnitz-gordon-2": "gollnitz-gordon-1", "gollnitz-2": "gollnitz-1",
                         "schur-2": "schur-1"}
            if kind == "TableRow" and key.split("/")[-1] in inherited:
                row["restriction_from"] = "tab-enumerative-dualities/" + inherited[key.split("/")[-1]]
            if proof_end:
                row["through_proof"] = proof_end
            if key in coverage:
                row.update(status="partial", coverage=coverage[key])
            if key in evaluations:
                evidence = evaluations[key]
                row["bounded_evaluation"] = {
                    "first_n": evidence["first_n"], "last_n": evidence["last_n"],
                    "records": "datasets/identity-table/evaluations.jsonl",
                }
                if row["status"] == "indexed":
                    row["status"] = "finite check"
            items.append(row)

        for item in outline["items"]:
            if item["item_type"] == "statement":
                labels = item["labels"]
                key = labels[0] if labels else "def-feasible-initial-part"
                proof = item["proof_span"]
                add(key, item["kind"], item["start_line"], item["end_line"],
                    int(proof.split("-")[-1]) if proof else None, item["refs"], labels)
        for i, line in enumerate(lines):
            match = re.search(r"\\begin\{(" + "|".join(CUSTOM) + r")\}", line)
            if not match:
                continue
            env = match[1]
            end = next(j for j in range(i+1, len(lines)) if r"\end{" + env + "}" in lines[j])
            args = "\n".join([line[match.end():], *lines[i+1:end]]).lstrip()
            args = re.sub(r"^\[[^\]]*\]", "", args)
            # Only the leading algorithm/line names are needed to expand the macro label.
            names = re.findall(r"\{([^{}]+)\}", args)
            algorithm = names[0]
            refs = [algorithm]
            if env in CUSTOM[:2]:
                refs.extend(algorithm + "-" + name for name in names[1:3 if env == CUSTOM[1] else 2])
                key = "+".join("freq-" + ref for ref in refs[1:])
                key = "lem-" + key
            else:
                key = ("the-trs-" if env == CUSTOM[2] else "the-tws-") + algorithm
            add(key, env, i+1, end+1, refs=refs)
        if chapter == 3:
            add("tabulate-complexity", "Prose", 1078, 1081)
            for key, lo, hi in TABLE:
                add("tab-enumerative-dualities/" + key, "TableRow", lo, hi)
            for key, lo, hi in EXAMPLES:
                add("example/" + key, "WorkedExample", lo, hi)
        if chapter == 5:
            add("partition-count-increasing", "Prose", 754, 755)
            add("total-ones", "Prose", 1545, 1550)
            add("eqn-sum-pn-m-n'", "Equation", 1635, 1645)
    ids = [item["id"] for item in items]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate item IDs: " + str([k for k,v in Counter(ids).items() if v > 1]))
    return sorted(items, key=lambda r: (r["chapter"], r["lines"][0], r["id"]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("outliner", type=Path, help="scripts/tex_outline.py from " + PIN)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if hashlib.sha256(args.outliner.read_bytes()).hexdigest() != SCRIPT_SHA:
        p.error("wrong outliner revision")
    for path, expected in SOURCE_HASHES.items():
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != expected:
            p.error(f"source differs from {SOURCE_REVISION}: {path}")
    rows = index(args.outliner)
    data = dict(source_revision=SOURCE_REVISION, outliner_revision=PIN,
                counts=dict(sorted(Counter(r["kind"] for r in rows).items())), items=rows)
    output = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    path = ROOT / "inventory/chapters.json"
    if args.check:
        if path.read_text() != output:
            raise SystemExit("inventory differs")
    else:
        path.write_text(output)


if __name__ == "__main__":
    main()
