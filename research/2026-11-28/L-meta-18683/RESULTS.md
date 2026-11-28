# L-meta-18683

Lean checked a 22-gate witness on every one of the 40 prescribed bits. The final statement asks for 21. The positive rows encode the sixteen edges of the 11-vertex graph. Its 24 maximal independent sets supply precisely the negative rows.

The theorem sharedStarGateFloor proves the exact lower bound of 22 for circuits that OR together star tests. Each test ANDs its center with a binary OR of neighbors. Centers may repeat and the OR computations for different tests may share arbitrary intermediates. The proof counts distinct internal nodes after removing singleton-support computations. A nontrivial union shared by two different centers would give a four-cycle. Edge coverage and the seven-vertex cover lower bound then give 22. The proof file also includes the unshared rectangle bound and the explicit witness.

The general 21-gate SAT search timed out. Induced-graph SAT searches fully rejected 45 of 142 selected isomorphism classes at their respective budgets and timed out on the other 97. The relaxation in residual.cpp grants free ORs of subsets of removed centers' residual neighborhoods and allows one extra shared binary gate before a formula. At a combined row cap of 16, none of 556 examined selections (of 566 eligible) met the target. A second run with a row cap of 19 covered all 111 eligible seven-edge selections and again found none. The depth-six prefix search on phi timed out on partitions 2 and 4. These computations leave general mixed circuits open.

The search combining 200 local gadgets checked 17,865,828 combinations without improving on 22. The final search allowing three extra gates after a fixed triangle gadget was stopped at 2026-11-28T13:38:00Z without a candidate.
