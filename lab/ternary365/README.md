# Endpoint charges near the 64-point ternary set

**Study v1.0.0, December 17, 2026.** This computer-assisted exclusion covers at most fifteen omissions of the six-digit ternary set in 365 consecutive positions. Any progression-free 65-set would have to omit at least sixteen of the seed sites, keep at most forty-eight, and add at least seventeen. Its existence remains undecided. The result gives no asymptotic formula for Erdős #142.

Read [the note](EndpointCharge.pdf) for the exact single-point cost, both directions of the argument, and the distinction between structural proofs and search results. The [earlier study](https://github.com/0thernes/erdos-142-atlas/tree/bdea45d548f2d526342dff329b92fcb0a1bcdc90/lab/attack18) gives the initial reductions and depth-thirteen result. This study was prepared with AI assistance in the collaborative research project. No priority or independent peer-review claim is made.

## Replay

From the extracted directory with Python 3.9+, Lean 4.35.0 and a C++20 compiler on x86-64 with POPCNT support, choose a command below. The default compiler is g++ and CXX overrides it. The two small wrapper files include a renamed main routine. GCC may warn about the return value of this unused function. The wrappers have explicit return statements and never invoke it.

~~~text
python -B replay.py
python -B replay.py --test
python -B replay.py --quick
python -B replay.py --full
~~~

The default audit and `--test` need only Python. Use a checkout with LF line endings or a Git archive. The audit requires exactly one manifest entry for each of 15 files and compares their bytes. It checks all 16 rows, all 1,536 prefix cells, all ten comparison rows and the transcription in Exhaustion.tex. The `--test` command also checks rejection of altered records, manifests, table entries and checkpoints using in-memory copies. For provenance, obtain the manifest and verifier from a trusted revision. Summaries alone cannot certify exhaustion.

The quick command replays Lean, literal controls, three eight-bit slices, an interrupted worker and the unsharded rows k = 0 through 6 for both pruning choices. The full command runs the entire C++ search in one pass and recomputes the ten baseline rows. It can take substantial time. Regenerate the paper with Tectonic using the supplied source and results table.

The integer search uses zero-based coordinates. A standalone run is built with the following commands.

~~~text
g++ -std=c++20 -O3 -mpopcnt cuts.cpp -o cuts
./cuts 15
~~~

The command returns 0 and prints EXHAUSTED only on whole-range completion. Subranges take two additional arguments for the first and last left deletion counts, inclusive, and print PARTIAL. A witness exits with code 7. The optional eight-bit shard wrapper is built with the same flags from resume.cpp. The following run partitions the upper six rows and can resume with the same executable and sources.

~~~text
g++ -std=c++20 -O3 -mpopcnt resume.cpp -o slices
python -B advance.py ./slices checkpoints 15 10 15
~~~

Use a separate, empty directory for a fresh computation. The controller reuses checkpoints with matching sources, executable and arguments. Each worker accepts only assigned mask keys and nonnegative integer counts within the mask bounds. A successful row must cover every assigned mask. If all counts were written but the process exit was never recorded, the worker recomputes that row. Run `--full` to compare with a fresh unpartitioned enumeration.

Each results.json row gives the candidate masks, prefixes, tail roots, tail calls and prefix recursion calls, in that order. Array index k gives the left-side deletion count. In subsets[k] the second index is the eight-bit mask of retained low labels. Comparison contains the same five columns from baseline.cpp for k = 0 through 9. It uses weaker pruning. The additional cuts implemented in cuts.cpp change the number of partial prefixes. They preserve the downstream enumeration. Lean checks the mathematical constraints on charges. The byte tables and the exhaustive search are checked by computation.
