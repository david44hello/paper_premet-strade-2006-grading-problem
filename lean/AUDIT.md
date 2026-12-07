# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PremetStrade.cor_4_3_conformal_seq` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.ex_6_1_type3` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.ex_6_2_type2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.ex_6_3_moser_cocycle` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_2_2_faithful` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_5_1_conformal_rigidity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_B_1_p_power` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_B_3_kunneth` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_B_4_power_kill` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_B_5_ideal_closure` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.lem_B_6_poly_coords` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.prop_2_1_equiv` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.prop_2_3_sep_aut` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.prop_4_1_pi_tilde` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.prop_5_2_strict_section` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.prop_B_2_G_membership` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_1_1_main1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_1_2_algebraic_core` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_1_2_main2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_1_3_moser_intro` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_2_4_non_h1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_3_1_h1_weights` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_4_2_moser_lift` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PremetStrade.thm_4_4_reductive_bridge` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
