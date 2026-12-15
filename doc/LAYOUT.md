# The layout of the repository

## 1. The top level

- `README.md`, `LICENSE`, `doc/` (this text, `PROOF.md`, `DIFFERENCES.md` and their tables).
- `make.ml` loads the proof; `check.ml` loads it and prints the theorem, the number of its
  hypotheses and the axioms of the session; `init.ml` does the same while HOL Light starts,
  which needs less memory (the heads of the three files say how they are used). HOL Light
  is started in the root of the repository: it finds a file first here and then in its own
  directory.
- `FLT/`: the files of the proof itself. A file here is cut down to what the top theorem
  `FERMAT_LAST_THEOREM` (`FLT/fermat_last_theorem.ml`) depends on: 1,229 of the 2,589 files
  are cut down, the others are whole. In 1,128 of the 1,229 a theorem was taken out, and
  a line at the head of the file says how many are kept (`Pruned for this repository: ..`);
  27 of the 1,128 keep no theorem, and their notice says that they stay for what they load
  and for the state of the parser that they set. The comments of the cut-down files were
  read again after the cut, so that they speak of what the files hold here: the sentences
  on theorems that were taken out are gone, and in 161 of the 1,229 files the whole head
  comment is gone and the notice stands first (files that keep less than a quarter of
  their theorems, and files whose head described only theorems that were taken out). No
  comment names a file that this repository does not hold. Two files are left as they
  were written, `FLT/zsigmondy.ml` and `FLT/ml_q_iacore.ml`: their comments still speak
  of theorems that are not kept.
- The library directories `Elliptic/`, `Library/`, `Algebra/`, `Modular/`, `ANT/`,
  `Multivariate/` and `100/`: whole files, and only the files that the top file loads.

| directory | files | lines | reached | what it holds |
|---|---:|---:|---:|---|
| `FLT/` | 2,589 | 3,395,657 | 3,016,378 | the proof itself: section 2 |
| `Elliptic/` | 125 | 315,109 | 186,817 | elliptic curves, isogenies, reduction, the Tate curve |
| `Library/` | 35 | 141,531 | 97,498 | modules, representations, group cohomology, `SL2` |
| `Algebra/` | 23 | 88,191 | 53,057 | commutative algebra, Hopf algebras, Galois cohomology |
| `Modular/` | 34 | 76,877 | 38,923 | modular forms, Hecke operators, newforms, Maass forms |
| `ANT/` | 17 | 20,227 | 15,396 | local fields and local class field theory |
| `Multivariate/` | 10 | 4,093 | 2,691 | lemmas of analysis, exponential sums |
| `100/` | 1 | 49 | 41 | lemmas on Dirichlet characters |
| all | 2,834 | 4,041,734 | 3,410,801 | |

"Lines" are the lines of the files as they stand here, comments and blank lines included.
"Reached" are the lines of the definitions and proofs that the top theorem depends on. In
`FLT/` the rest is comments, blank lines, the lines that load files and set the parser, and
19 definitions and theorems that are kept though the top theorem does not depend on them
(`DIFFERENCES.md`, section 3, has one).
The library directories hold more than the proof reads, because their files are whole: of
24 of the 125 files of `Elliptic/` the top theorem reaches nothing (among them the files
on the theorem of Mordell and Weil over number fields and on Diophantine sets); they are
loaded because files that are read load them.

The top file loads 180 more files, of HOL Light's own library (627,277 lines; the larger
parts: 33 files of its `Multivariate/` with 341,795 lines, 32 of its `Library/` with
144,657, 96 of its `ANT/` with 109,782). They are read from HOL Light and are not in this
repository; the top theorem reaches 300,775 of their lines.

The order of the load: every file names the files that it needs at its head, so the top
file `FLT/fermat_last_theorem.ml` brings the whole proof. Its head comment is an outline of
the proof; the file under it, `FLT/fermat_reduction_sqf.ml`, orders the files of the large
theorems and holds the reduction to them.

## 2. The files of `FLT/` by groups

The files are flat in one directory; the first part of a name is its group. The table goes
by the sections of `PROOF.md` (the number in parentheses). "Lines" are the lines of the
files as they stand here. The groups follow the names of the files; the table in section
10 of `PROOF.md` counts by subject, so the counts of the two tables differ (class field
theory, for one, is two rows here, with 63 and 33 files, and one block of 113 files
there).

| group (the main names) | files | lines | what it holds (section) |
|---|---:|---:|---|
| `fermat_*`, `frey*`, `ecswitch` | 7 | 1,756 | the top, the Frey curve, the switch (0-3, 7) |
| `flt_regular*`, `kummer_lemma` | 10 | 10,743 | Kummer's theorem for regular primes (1, 7) |
| `ecnotions`, `mfnotions`, `qbar*`, `zbar` | 9 | 8,286 | the notions; the algebraic closure (2) |
| `mg_s_*`, `gl2_torus_*` | 30 | 60,067 | the types of the form of weight one (step 6) (4) |
| `lt*` | 22 | 27,545 | Galois side, form of weight one (steps 1, 4) (4) |
| `theta*`, `weil*` | 28 | 68,675 | the theta series (step 2) (4) |
| `cbd_*` | 179 | 531,380 | the two cyclic descents (step 3) (4) |
| `ds*`, `artin*`, `tateglobal_*`, `rds_*` | 23 | 47,138 | the level, L-series (steps 4, 5) (4) |
| `adel*`, `arch*`, `spectral*`, `cusp*`, `tatelocal_*` | 105 | 204,277 | adelic analysis (4) |
| `ml_aut_*` | 101 | 169,935 | modularity lifting: the Hecke side (5) |
| `ml_rt_*`, `tracelifts*`, `rungbound_*` | 59 | 54,249 | rings of traces, the ladder (5) |
| `ml_p_*`, `ml_q_*`, `ml_frame_*`, other `ml_*` | 54 | 84,964 | at `p`, at `q`, the top (5, 8) |
| `tw*`, `iatw*`, `ihara*`, `patching`, `numcrit` | 30 | 55,847 | Taylor-Wiles, patching (5, 8) |
| `gs*`, `cont*`, `galrep*`, `def*` | 28 | 176,607 | Galois cohomology, deformations (5) |
| `localfield_*`, `idel*`, `sunit_*`, `cft_*`, `brauer_*` | 63 | 203,274 | class field theory (5) |
| `flat*`, `hopf*` | 23 | 78,218 | Hopf algebras and the flat condition (5, 6) |
| `mg_cover*` | 63 | 80,016 | the reduction with two components: the theory (6) |
| `mg_x0*` | 165 | 107,089 | `X_0` at a prime: models, nodes, instances (6) |
| `mg_g6*`, `mg_ig_*`, `mg_lift_*`, `mg_jone_*` | 137 | 104,951 | the ramified character (6) |
| `mg_ip_*` | 33 | 13,958 | the residue prime in the level (6, 8) |
| `mg_eisenstein_*`, `mg_frey_*`, `mg_selmer_*` | 47 | 33,055 | the third step and the bound (7) |
| `mg_ribet_*`, `mg_rb_*`, `mg_g8_*` | 13 | 5,715 | level lowering (8) |
| other `mg_*` | 309 | 250,815 | existence, lattices, eigenplanes, flat models (6) |
| `curve*` | 126 | 203,063 | curves as function fields, class groups (6) |
| `modcurve_*`, `jzero*`, `jone*`, `level_*` | 274 | 187,834 | modular curves (6) |
| `mf_*`, `coh*`, `hecke*` | 248 | 184,442 | modular forms, Hecke algebras (5, 6, 9) |
| `ec*`, `tatelaw`, `tateseries` | 36 | 28,945 | elliptic curves and the Tate curve (2, 6) |
| every other name | 339 | 407,131 | single names: the table below |
| `*_state` | 28 | 5,682 | no theorem: they set the state of the parser |
| all | 2,589 | 3,395,657 | |

The names in the first column are the main ones of each group; a group also takes the
few files with other names that belong to its subject (the regular primes take
`FLT/cyclotomic_class.ml` and `FLT/hermite_class.ml`). The files with single names, by
subject:

| subject | files | lines | the two largest files |
|---|---:|---:|---|
| analysis on the adeles, Haar measures | 57 | 114,343 | `localgl2`, `siegelsets` |
| Galois representations, local conditions | 61 | 58,800 | `tatereduction`, `ordinary` |
| commutative algebra and valuations | 90 | 58,791 | `zsigmondy`, `valuation_finite` |
| class field theory, the two inequalities | 33 | 55,536 | `second_inequality`, `dirichletidele` |
| Hopf algebras and the flat condition | 9 | 36,546 | `finflat`, `unitkummerflat` |
| modularity lifting | 9 | 21,528 | `manin_form`, `manin_pairing` |
| modular forms and the modular group | 20 | 19,501 | `fundomain`, `sl2transferexact` |
| modular curves | 37 | 16,767 | `xhhecke`, `xhdiamondcomm` |
| Langlands and Tunnell | 7 | 13,004 | `localgl2iwahori`, `heckecharartin` |
| curves | 10 | 9,303 | `ratfuncplaces`, `twochartfibre` |
| elliptic curves | 2 | 2,012 | `velu_reduction`, `tatemodulefree` |
| the irreducibility | 4 | 1,000 | `eisquotient`, `eiskernelkills` |
