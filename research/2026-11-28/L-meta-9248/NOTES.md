# L-meta-9248

The requested theorem excludes RUP refutations of the five-pigeon, four-hole formula with at most twelve learned clauses. A learned empty clause counts toward the limit. Lean stores learned clauses newest first. The integer trace files here use chronological order. Literal number `4*p+h+1` means pigeon `p` occupies hole `h`. A negative integer negates that literal; zero terminates each clause.

The project’s accepted L-meta-9237 rules out six learned clauses. L-meta-9250 contains a verified twenty-clause witness. The desk separately reports a thirteen-clause computation.

The best local kernel-checked witness so far is `Upper14.lean`, a fourteen-clause construction. Its last clause is empty. The input trace is `proof-9351-14.txt`. The independently implemented `replay.py` reproduces each unit implication, then emits an explicit proof of every learning step against the exact project definitions. The kernel elaborated the file successfully; `upper14.log` contains the linter output. No positive witness at length fourteen settles the assigned negative assertion at length twelve.

The smaller grid PHP(4,3) has an exact optimum of five. The lower bound is the existing L-meta-9208; `UpperSmall.lean` provides a new kernel-checked five-clause witness. Its inputs and log are `small-9431-5.txt` and `upper-small.log`.

The work on 12 clauses includes randomized clause learning, shrinking, permutation-based splicing, searches for replacements of two clauses by one, generic unit/binary suffix completion, and SAT encodings with selected clauses fixed. Of 45 short SAT cases, eight were UNSAT under their fixed-clause restrictions, eight already had an invalid fixed prefix, and 29 timed out. These outcomes concern those restricted cases only.

The projection that fixes a pigeon in one hole reduces PHP(5,4) to the smaller grid. Lifting a five-clause small-grid proof under this assumption yields a proof of the negative unit for that placement. A constructive search tried 40,000 randomized progressions of such lifts from 1,627 recorded small-grid templates, minimized the lifted clauses in each changing database, and replayed the results independently. Its shortest full run was 20 clauses. Combining existing full-grid proofs therefore gave the best verified upper bound in this investigation.

The replacement search works from existing chronological proofs. One variant drops two clauses and inserts a single candidate in the earliest position. A second admits all surviving clauses currently derivable before making a replacement. A third drops three clauses and searches for two repairs. Candidate replacements are derived by propagation. The exploration caps the enumeration within each neighborhood, so completion of a run does not constitute a universal lower bound.

## Unresolved directions

A proof of the negative target must cover every possible learned clause and learning order. L-meta-9237 obtains its lower bound by restricting placements to PHP(4,3). The smaller optimum of five is now attained, so an improvement by this route needs additional information, for example the shapes of the smallest restricted proofs and the clauses deleted by several different restrictions. The bounded SAT encoder here supports dynamic learned clauses and acyclic UCP reasons, but its runs fixed many clause positions. A complete finite lower-bound proof would also require a Lean-checked completeness transfer and an exhaustive certificate.

An explicit 13-clause trace matching the desk report would be a new starting point for a one-clause reduction to 12. The checked 14-clause trace is available for further constructive work in the meantime.

All capped replacement runs completed. The fixed-order search finished 1,500 local iterations and 3,500 on each of three phi workers. The reordered two-clause search finished 2,500 iterations, and the three-clause search finished 2,500. Their shortest independently replayed refutations had fourteen clauses. The formal bounds retained here for PHP(5,4) are therefore 7 through 14 inclusive. The desk's thirteen-clause upper remains independently unverified.
