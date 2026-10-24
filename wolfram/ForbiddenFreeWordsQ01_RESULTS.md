# Forbidden Free-Bit Words, `{A,B,C,D}` Block Subshift & Entropy Decay for `Q01` (Period 2)

## 1. Setup (`Rule30PeriodTwo.lean` & `Rule30ZeroBoundary.lean`)

Under an alternating center column `cell (T + 2*k) 0 = true ∧ cell (T + 2*k + 1) 0 = false`,
define the **free bits** on column `-1` at the white center steps:
$$s_k = \text{cell}(T + 2k + 1, -1).$$
At every white center step `t = T + 2*k + 1`, `left_of_white` (`Rule30PeriodTwo.p1_odd`) forces:
$$\text{cell}(t, 1) = \neg s_k.$$
And by `Rule30ZeroBoundary.alternating_free_bits_clock` (`free_not_eventuallyPeriodic`),
**`s_k` can never be eventually periodic** for any finite start.

Previously, `Rule30ZeroBoundary.lean` established only two forbidden words for `s_k`:
- `00` (length 2, `Rule30PeriodTwo.golden`)
- `11111` (length 5, `col1_black_among_five`, checked via `allLists 11` over `2^11 = 2048` states).

---

## 2. Exact Subset DFA, SCC Fracturing & Topological Entropy Decay (`K = 2..15`)

Using the 2-step conditioned right-strip subset transfer operator
`stepFreeBit K b S = image K true (image K false (filterFreeBit K b S))`
(`wolfram/CheckQ01SubsetDFA.wls`, `wolfram/CheckQ01SubsetDFA_Sparse.wls`), the reachable subset
states from `fullSet K` form a **finite deterministic automaton (DFA)** recognizing the exact
over-approximating regular language of allowed free-bit words at strip width `K`:

| Width `K` | Strip states `2^K` | Reachable DFA states | Max subset size `|S|` | Spectral radius `rho_K` | Topological entropy `h_K = log2(rho_K)` | Non-trivial SCC `(size, rho)` |
|---|---|---|---|---|---|---|
| `K = 2` | 4 | **2** | 3 | `1.618034` | **`0.69424`** | `(2, 1.6180)` |
| `K = 3` | 8 | **3** | 6 | `1.618034` | **`0.69424`** | `(2, 1.6180)` |
| `K = 4` | 16 | **6** | 12 | `1.534158` | **`0.61745`** | `(5, 1.5342)` |
| `K = 5` | 32 | **13** | 24 | `1.423079` | **`0.50902`** | `(9, 1.4231)` |
| `K = 6` | 64 | **31** | 40 | `1.358001` | **`0.44148`** | `(25, 1.3580)` |
| `K = 7` | 128 | **42** | 62 | `1.298868` | **`0.37725`** | `(25, 1.2989)` |
| `K = 8` | 256 | **56** | 104 | `1.280057` | **`0.35621`** | `(35, 1.2801)` |
| `K = 9` | 512 | **84** | 180 | `1.250324` | **`0.32230`** | `(40, 1.2503)` |
| `K = 10` | 1,024 | **155** | 314 | `1.244987` | **`0.31613`** | `(86, 1.2450), (4, 1.0000)` |
| `K = 11` | 2,048 | **241** | 582 | `1.218543` | **`0.28516`** | `(153, 1.2185), (4, 1.0000)` |
| `K = 12` | 4,096 | **402** | 1,084 | `1.195685` | **`0.25784`** | `(151, 1.1957), (36, 1.1057), (4, 1.0), (2, 1.0), (2, 1.0)` |
| `K = 13` | 8,192 | **604** | 2,028 | `1.193037` | **`0.25464`** | `(226, 1.1930), (8, 1.0), (4, 1.0), (2, 1.0), (2, 1.0)` |
| `K = 14` | 16,384 | **919** | 3,820 | `1.184419` | **`0.24418`** | `(376, 1.1844), (8, 1.0), (4, 1.0), (2, 1.0)` |
| `K = 15` | 32,768 | **1,493** | 7,222 | `1.172658` | **`0.22978`** | `(487, 1.1727), (16, 1.0), (8, 1.0), (4, 1.0)` |

### Key Structural Discovery: 2-Adic SCC Peeling (`2, 4, 8, 16`)
As `K` increases from `10` to `15`, sub-components of the main SCC fracture off and collapse into
**zero-entropy (`rho = 1.0`) periodic cycles of power-of-2 periods `2, 4, 8, 16`**:
- At `K = 12`, a `36`-state SCC (`rho = 1.1057`) splits off the main SCC; at `K = 13`, that entire
  `36`-state SCC collapses into a single **period-`8` cycle (`rho = 1.0`)**.
- At `K = 14..15`, the isolated period-`2` cycles die or merge into a **period-`16` cycle (`rho = 1.0`)**.
- Every zero-entropy periodic cycle (`rho = 1.0`) is automatically excluded on the left half by
  `Rule30ZeroBoundary.alternating_free_bits_clock` (`free_not_eventuallyPeriodic`).

---

## 3. Minimal Forbidden Words in `{A = 01, B = 011, C = 0111, D = 01111}` Block Coordinates

Because `00` (`K = 2`) and `11111` (`K = 4`) are forbidden, every allowed free-bit sequence (after
its first `0`) is uniquely a concatenation of blocks from the 4-letter alphabet:
$$A = \mathtt{01}, \quad B = \mathtt{011}, \quad C = \mathtt{0111}, \quad D = \mathtt{01111}.$$

In block coordinates (`wolfram/AnalyzeABCDBlockLanguage.wls`), the minimal forbidden block words
of length `<= 6` by strip width `K` are:

- **`K = 5` (32 states)**:
  `BA` (`1011010`), `BC` (`101101110`)
- **`K = 6` (64 states)**:
  `AB` (`010110`), `AAD` (`1010101111`), `ACB` (`10101110110`), `BDA` (`101101111010`), `BDC` (`10110111101110`)
- **`K = 7` (128 states)**:
  `ACA` (`1010111010`), `ACC` (`101011101110`)
  *(Consequence: since `AB`, `ACA`, `ACB`, `ACC` are all forbidden at `K <= 7`, **every `AC` block pair must be followed by `D` (`ACD`)**!)*
- **`K = 8` (256 states)**:
  `ADDA`, `ADDC`, `CCDA`, `CCDC`, `DCDA`, `DCDC`, `CCDDA`, `CCDDC`, `DCDDA`, `DCDDC`
- **`K = 9` (512 states)**:
  `CDC`, `DCB`, `DCD`, `DDC`
  *(Consequence: every `DC` block pair must be followed by `A` or `C`, and `CDC` forbids `C -> D -> C`!)*
- **`K = 10` (1,024 states)**:
  `CCDB`, `BBDDAC`, `BBDDDA`, `CBDDAC`, `CBDDDA`, `CCDDDA`, `DCCAAC`
- **`K = 11` (2,048 states)**:
  `CDAC`, `ADADD`, `BBDDA`, `CBDDA`, `DDDAC`, `AACDDA`, `ACDDDA`, `BDBDDA`, `CDDADD`

---

## 4. Formal Lean 4 Verification (`Rule30PrizeKit/Rule30PeriodTwoForbiddenWords.lean`)

All core soundness lemmas (`enc_stepFreeBit`, `enc_runFreeWord`, `not_freeWord_of_cert`) and the
`decide +kernel` certificates for `K = 2, 4, 5, 6, 7, 9` (`forbidden_00_K2`, `forbidden_11111_K4`,
`forbidden_BA_BC_K5`, `forbidden_AB_AAD_K6`, `forbidden_AC_BD_K7`, `forbidden_CDC_DCB_DCD_DDC_K9`)
are formalized and verified in [`Rule30PeriodTwoForbiddenWords.lean`](../Rule30PrizeKit/Rule30PeriodTwoForbiddenWords.lean).
