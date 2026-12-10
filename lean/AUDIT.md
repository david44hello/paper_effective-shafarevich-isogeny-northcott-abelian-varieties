# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 7 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Shafarevich.bad_reduction_sets` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.cocycle_descent_count` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.continuous_trace_separator` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.embedded_field_count` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.galois_trace_extension` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.height_box` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.integral_box_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.projective_box_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.projective_northcott` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.relative_field_count` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shafarevich.single_point_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShafarevichCompanion.separating_prime_of_input` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShafarevichCompanion.unfixed_count` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
