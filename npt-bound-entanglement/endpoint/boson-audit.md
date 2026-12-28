# Cross-check of the four-copy symmetric certificate

The exact proof and authoritative verification are in bosonic-four.md,
boson-paths.md and verify_boson4.py. To run a second, floating-point
implementation, use Python with NumPy and SciPy.

    python -B audit_boson4.py

The audit takes only the supplied boson4.json.gz as data. It uses
orthonormal paths, independent adjacent swaps and sparse transpose
maps in fusion_boson.py and boson_cones.py. The physical eigenvalue,
isometry and explicit frame tests use boson_tests.py. It does not
import the rational path implementation. To convert the multiplier
coordinates it obtains a strip scale by reading a coefficient of the
unit symmetric vector. It then checks the three minimum eigenvalues
on the supplied multiplier ranges, the untransposed residual and
twelve seeded complex qubit-supported inputs including four zeros.
The smallest of the three multiplier minima is about 0.00001976.
The shifted residual rank sum is 355 at tolerance 1e−9. Its most
negative numerical eigenvalue is about −2.2e−14. The twelve direct
checks have errors below 4e−16.

The audit uses only blocks with a nonempty invariant space under the
three-register average. There are 61 three-row blocks of this kind.
The exact verifier tests all 63 three-row blocks before omitting any
zero-dimensional invariant spaces. Two of the 63 have a vanishing
three-register projection. Both implementations use the same shift
of 1/20000. The floating-point audit is for comparison only.
