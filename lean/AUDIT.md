# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AnosovRigidity.eq_6_4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.eq_7_8` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.eq_7_8_cauchy_schwarz` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.eq_7_9` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.eq_7_9_eigenvalues` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec6_third_deriv` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec6_witness_quadratic` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec6_witness_quartic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec7_amgm_det` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec7_case2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec7_d_div_h0` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec7_exact_marking` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnosovRigidity.sec8_small_interval` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
