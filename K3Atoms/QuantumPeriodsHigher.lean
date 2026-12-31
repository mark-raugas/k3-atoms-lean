module

public import Mathlib
public import K3Atoms.QuantumPeriods
public import K3Atoms.Periods

/-!
# Quantum periods of the cubic oscillator on the symmetric slice: `Z₆, …, Z₁₆`

Supports the paragraph "Higher orders" of §`subsec:det-numerics` (v3: l. 5280–5285) of
arXiv:2608.12191, which gives `Z_{2k}(γ₋)(a) = K_{2k} a^{5/4−5k/2}` on `b = 0` with
`K₆ = −7.03472675 (1 − i)`, `K₈ = −228.026647 (1 + i)` (by contour integration), and
`K₁₀, …, K₁₆` in the code; these enter the optimal truncation through `Z₁₆`
(v3: l. 5176–5179). Here the constants are exact: rational multiples of the slice periods.

Conventions as in `K3Atoms.QuantumPeriods`, on the slice `b = 0`: `Q = x³ + a x`, `y² = Q`,
`s₀ = y`, `s_n = N_n / y^{3n−1}`. With the weights `x : 2`, `a : 4`, `N_n` is weighted
homogeneous of weight `4n` and even in `x`.

## Main definitions

* `NS1`–`NS16`: the WKB numerators `N₁, …, N₁₆` on `b = 0`; `wkbSlice a n = N_n` (`N₀ = 1`);
* `PS6`–`PS16`: the primitives of the Griffiths–Dwork certificates.

## Main results

1. *Riccati recursion* (`riccati_slice`): for `1 ≤ n ≤ 16`,
   `2 N_n = −(N_{n−1}' Q − ((3n−4)/2) N_{n−1} Q') − ∑_{i=1}^{n−1} N_i N_{n−i}` on `b = 0`;
   `NS2_eq`–`NS4_eq` identify `N₁, …, N₄` with `QuantumPeriods.N1`–`N4` at `b = 0`.
2. *Griffiths–Dwork certificates* (`Z6_slice_certificate`, …, `Z16_slice_certificate`):
   `a^e N_{2k} = r_k x^ε Q^{3k−1} + P_{2k}' Q − ((6k−3)/2) P_{2k} Q'` as polynomial identities
   over any field of characteristic zero, with `ε = 0`, `e = (10k−6)/4` for odd `k` and
   `ε = 1`, `e = (10k−4)/4` for even `k`, and
   | `k` | `e` | `r_k` |
   |---|---|---|
   | 3 | 6 | `−435149/229376` |
   | 4 | 9 | `2822232963/20971520` |
   | 5 | 11 | `5489151127005/1476395008` |
   | 6 | 14 | `−6803075635196649/8589934592` |
   | 7 | 16 | `−14224761286783365675/274877906944` |
   | 8 | 19 | `511262934291594761018976387/22869841857740800` |
   (for `k = 1, 2`: `r = 1/16`, `e = 1` and `r = −1617/5120`, `e = 4`, which is
   `QuantumPeriods.Z2_symmetric_slice`, `QuantumPeriods.Z4_symmetric_slice`).
3. *Periods* (`Z6_slice_period`, …, `Z16_slice_period`): for every holomorphic branch `y` of
   `√(x³ + a x)`, `a ≠ 0`, and every closed `C¹` path `γ`,
   `∮_γ s_{2k} dz = r_k a^{−e} ∮_γ dz/y` (odd `k`) and `r_k a^{−e} ∮_γ z dz/y` (even `k`);
   `period_of_certificate` is the general step from a certificate to periods.

With `A(γ₋) = e^{−iπ/4} B(1/4, 1/2)` and `B(γ₋) = −e^{iπ/4} B(3/4, 1/2)` at `a = 1`
(fixed by `Z₂ = A/16a`, `Z₄ = −(1617/5120) a^{−4} B` and the printed `K₂`, `K₄`), this gives
`K_{2k} = r_k e^{−iπ/4} B(1/4, 1/2)` for odd `k` and `K_{2k} = −r_k e^{iπ/4} B(3/4, 1/2)`
for even `k`; e.g. `K₆ = −(435149/229376) e^{−iπ/4} B(1/4, 1/2) = −7.0347267521… (1 − i)` and
`K₈ = −(2822232963/20971520) e^{iπ/4} B(3/4, 1/2) = −228.0266470518… (1 + i)`, in agreement
with the printed values. The evaluation of `A(γ₋)`, `B(γ₋)` (on an explicit `γ₋`) and the
resulting `K_{2k}` are in `K3Atoms.SliceBetaPeriods` (`gammaMinus_periods`, `K6_eq`, …).

## Implementation notes

The polynomial data were produced by a sympy script for the Griffiths–Dwork reduction, which
also cross-checks the `K_{2k}` against an independent 30-digit contour integration (relative
difference below `10⁻¹⁸` for `k ≤ 8`); nothing from sympy is trusted, every identity is
re-proved here by `Polynomial.funext` and `ring`. The certificates are stated for symbolic `a`
(weighted homogeneity makes this no larger than `a = 1`). Uniqueness of the coefficients (the
analogue of `QuantumPeriods.gd_unique_Z4`) is not proved for `k ≥ 3`; the period identities do
not need it.

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`, §`subsec:det-numerics`
-/

@[expose] public section

open Polynomial

namespace K3Atoms.QuantumPeriodsHigher

open QuantumPeriods

section Data

variable {K : Type*} [Field K]

/-- `N₁` on `b = 0`: `s₁ = N₁ / y^2`. -/
noncomputable def NS1 (a : K) : K[X] :=
        C (-3/4) * X ^ 2
    + C (-1/4 * a)

/-- `N₂` on `b = 0`: `s₂ = N₂ / y^5`. -/
noncomputable def NS2 (a : K) : K[X] :=
        C (-21/32) * X ^ 4
    + C (-3/16 * a) * X ^ 2
    + C (-5/32 * a ^ 2)

/-- `N₃` on `b = 0`: `s₃ = N₃ / y^8`. -/
noncomputable def NS3 (a : K) : K[X] :=
        C (-105/64) * X ^ 6
    + C (-21/64 * a) * X ^ 4
    + C (-51/64 * a ^ 2) * X ^ 2
    + C (-15/64 * a ^ 3)

/-- `N₄` on `b = 0`: `s₄ = N₄ / y^11`. -/
noncomputable def NS4 (a : K) : K[X] :=
        C (-13041/2048) * X ^ 8
    + C (-231/512 * a) * X ^ 6
    + C (-4899/1024 * a ^ 2) * X ^ 4
    + C (-1335/512 * a ^ 3) * X ^ 2
    + C (-1105/2048 * a ^ 4)

/-- `N₅` on `b = 0`: `s₅ = N₅ / y^14`. -/
noncomputable def NS5 (a : K) : K[X] :=
        C (-33705/1024) * X ^ 10
    + C (3213/1024 * a) * X ^ 8
    + C (-17577/512 * a ^ 2) * X ^ 6
    + C (-13311/512 * a ^ 3) * X ^ 4
    + C (-10485/1024 * a ^ 4) * X ^ 2
    + C (-1695/1024 * a ^ 5)

/-- `N₆` on `b = 0`: `s₆ = N₆ / y^17`. -/
noncomputable def NS6 (a : K) : K[X] :=
        C (-13844061/65536) * X ^ 12
    + C (2027151/32768 * a) * X ^ 10
    + C (-18978435/65536 * a ^ 2) * X ^ 8
    + C (-4416375/16384 * a ^ 3) * X ^ 6
    + C (-9989907/65536 * a ^ 4) * X ^ 4
    + C (-1555665/32768 * a ^ 5) * X ^ 2
    + C (-414125/65536 * a ^ 6)

/-- `N₇` on `b = 0`: `s₇ = N₇ / y^20`. -/
noncomputable def NS7 (a : K) : K[X] :=
        C (-3310335/2048) * X ^ 14
    + C (1711647/2048 * a) * X ^ 12
    + C (-5779809/2048 * a ^ 2) * X ^ 10
    + C (-6155919/2048 * a ^ 3) * X ^ 8
    + C (-4464513/2048 * a ^ 4) * X ^ 6
    + C (-2017215/2048 * a ^ 5) * X ^ 4
    + C (-521055/2048 * a ^ 6) * X ^ 2
    + C (-59025/2048 * a ^ 7)

/-- `N₈` on `b = 0`: `s₈ = N₈ / y^23`. -/
noncomputable def NS8 (a : K) : K[X] :=
        C (-120428370405/8388608) * X ^ 16
    + C (11502700461/1048576 * a) * X ^ 14
    + C (-65617190163/2097152 * a ^ 2) * X ^ 12
    + C (-38087788725/1048576 * a ^ 3) * X ^ 10
    + C (-133443104751/4194304 * a ^ 4) * X ^ 8
    + C (-19500981669/1048576 * a ^ 5) * X ^ 6
    + C (-14704191795/2097152 * a ^ 6) * X ^ 4
    + C (-1624188675/1048576 * a ^ 7) * X ^ 2
    + C (-1282031525/8388608 * a ^ 8)

/-- `N₉` on `b = 0`: `s₉ = N₉ / y^26`. -/
noncomputable def NS9 (a : K) : K[X] :=
        C (-38057728905/262144) * X ^ 18
    + C (39233310417/262144 * a) * X ^ 16
    + C (-25518414663/65536 * a ^ 2) * X ^ 14
    + C (-31153452057/65536 * a ^ 3) * X ^ 12
    + C (-63567095571/131072 * a ^ 4) * X ^ 10
    + C (-45188006949/131072 * a ^ 5) * X ^ 8
    + C (-11076615135/65536 * a ^ 6) * X ^ 6
    + C (-3586320945/65536 * a ^ 7) * X ^ 4
    + C (-2770032825/262144 * a ^ 8) * X ^ 2
    + C (-242183775/262144 * a ^ 9)

/-- `N₁₀` on `b = 0`: `s₁₀ = N₁₀ / y^29`. -/
noncomputable def NS10 (a : K) : K[X] :=
        C (-442172379460707/268435456) * X ^ 20
    + C (290685561096231/134217728 * a) * X ^ 18
    + C (-1443294365999031/268435456 * a ^ 2) * X ^ 16
    + C (-225250946345691/33554432 * a ^ 3) * X ^ 14
    + C (-1046215583288379/134217728 * a ^ 4) * X ^ 12
    + C (-435103438492827/67108864 * a ^ 5) * X ^ 10
    + C (-521057316551499/134217728 * a ^ 6) * X ^ 8
    + C (-55038050140155/33554432 * a ^ 7) * X ^ 6
    + C (-124985290870695/268435456 * a ^ 8) * X ^ 4
    + C (-10721278083225/134217728 * a ^ 9) * X ^ 2
    + C (-1683480621875/268435456 * a ^ 10)

/-- `N₁₁` on `b = 0`: `s₁₁ = N₁₁ / y^32`. -/
noncomputable def NS11 (a : K) : K[X] :=
        C (-86932521373005/4194304) * X ^ 22
    + C (140289418465119/4194304 * a) * X ^ 20
    + C (-342097113705795/4194304 * a ^ 2) * X ^ 18
    + C (-427069069939575/4194304 * a ^ 3) * X ^ 16
    + C (-278018161052625/2097152 * a ^ 4) * X ^ 14
    + C (-263547509903685/2097152 * a ^ 5) * X ^ 12
    + C (-185323250711043/2097152 * a ^ 6) * X ^ 10
    + C (-95928869985255/2097152 * a ^ 7) * X ^ 8
    + C (-71256411672705/4194304 * a ^ 8) * X ^ 6
    + C (-18012654443205/4194304 * a ^ 9) * X ^ 4
    + C (-2780785333575/4194304 * a ^ 10) * X ^ 2
    + C (-198147676875/4194304 * a ^ 11)

/-- `N₁₂` on `b = 0`: `s₁₂ = N₁₂ / y^35`. -/
noncomputable def NS12 (a : K) : K[X] :=
        C (-4921570654204157541/17179869184) * X ^ 24
    + C (2369829485886722055/4294967296 * a) * X ^ 22
    + C (-11576670925058887221/8589934592 * a ^ 2) * X ^ 20
    + C (-7089289088958816453/4294967296 * a ^ 3) * X ^ 18
    + C (-41018008501680680043/17179869184 * a ^ 4) * X ^ 16
    + C (-5434480805538529017/2147483648 * a ^ 5) * X ^ 14
    + C (-8738088977311351443/4294967296 * a ^ 6) * X ^ 12
    + C (-2663075635701497001/2147483648 * a ^ 7) * X ^ 10
    + C (-9716454541329707403/17179869184 * a ^ 8) * X ^ 8
    + C (-805060572701192085/4294967296 * a ^ 9) * X ^ 6
    + C (-366927660124123125/8589934592 * a ^ 10) * X ^ 4
    + C (-25748526427307625/4294967296 * a ^ 11) * X ^ 2
    + C (-6718940277925125/17179869184 * a ^ 12)

/-- `N₁₃` on `b = 0`: `s₁₃ = N₁₃ / y^38`. -/
noncomputable def NS13 (a : K) : K[X] :=
        C (-72396024022624995/16777216) * X ^ 26
    + C (162912955550885127/16777216 * a) * X ^ 24
    + C (-201999062082229209/8388608 * a ^ 2) * X ^ 22
    + C (-238707098326047015/8388608 * a ^ 3) * X ^ 20
    + C (-763516376746047225/16777216 * a ^ 4) * X ^ 18
    + C (-891757865223850275/16777216 * a ^ 5) * X ^ 16
    + C (-200963976159062907/4194304 * a ^ 6) * X ^ 14
    + C (-140381832627746397/4194304 * a ^ 7) * X ^ 12
    + C (-302190766215619365/16777216 * a ^ 8) * X ^ 10
    + C (-123209618164407855/16777216 * a ^ 9) * X ^ 8
    + C (-18436344158272545/8388608 * a ^ 10) * X ^ 6
    + C (-3825205380608175/8388608 * a ^ 11) * X ^ 4
    + C (-984340821081375/16777216 * a ^ 12) * X ^ 2
    + C (-59217351295125/16777216 * a ^ 13)

/-- `N₁₄` on `b = 0`: `s₁₄ = N₁₄ / y^41`. -/
noncomputable def NS14 (a : K) : K[X] :=
        C (-38682260619546019828653/549755813888) * X ^ 28
    + C (50002355578844094304851/274877906944 * a) * X ^ 26
    + C (-254180805021066933006543/549755813888 * a ^ 2) * X ^ 24
    + C (-71353163297872767161529/137438953472 * a ^ 3) * X ^ 22
    + C (-504102712870326142636245/549755813888 * a ^ 4) * X ^ 20
    + C (-320645173598522157861315/274877906944 * a ^ 5) * X ^ 18
    + C (-638678209527825457446351/549755813888 * a ^ 6) * X ^ 16
    + C (-62664302565695969488575/68719476736 * a ^ 7) * X ^ 14
    + C (-309759734398871750108319/549755813888 * a ^ 8) * X ^ 12
    + C (-74636159167463057753571/274877906944 * a ^ 9) * X ^ 10
    + C (-55038169616586183663525/549755813888 * a ^ 10) * X ^ 8
    + C (-3754095689872330421625/137438953472 * a ^ 11) * X ^ 6
    + C (-2859820712967271319775/549755813888 * a ^ 12) * X ^ 4
    + C (-169855103311898338125/274877906944 * a ^ 13) * X ^ 2
    + C (-18962375127249928125/549755813888 * a ^ 14)

/-- `N₁₅` on `b = 0`: `s₁₅ = N₁₅ / y^44`. -/
noncomputable def NS15 (a : K) : K[X] :=
        C (-331487659779024572145/268435456) * X ^ 30
    + C (971275477237051227759/268435456 * a) * X ^ 28
    + C (-2547084323945713985937/268435456 * a ^ 2) * X ^ 26
    + C (-2677542543688567552641/268435456 * a ^ 3) * X ^ 24
    + C (-5234822036140851659925/268435456 * a ^ 4) * X ^ 22
    + C (-7183790507587196860245/268435456 * a ^ 5) * X ^ 20
    + C (-7813775900803021351461/268435456 * a ^ 6) * X ^ 18
    + C (-6789418066059101694837/268435456 * a ^ 7) * X ^ 16
    + C (-4721908184422462164051/268435456 * a ^ 8) * X ^ 14
    + C (-2616534576950901875955/268435456 * a ^ 9) * X ^ 12
    + C (-1141789623465399969555/268435456 * a ^ 10) * X ^ 10
    + C (-384275580450973217955/268435456 * a ^ 11) * X ^ 8
    + C (-96343994155629615975/268435456 * a ^ 12) * X ^ 6
    + C (-16957321654970723175/268435456 * a ^ 13) * X ^ 4
    + C (-1870795084421712375/268435456 * a ^ 14) * X ^ 2
    + C (-97404235669134375/268435456 * a ^ 15)

/-- `N₁₆` on `b = 0`: `s₁₆ = N₁₆ / y^47`. -/
noncomputable def NS16 (a : K) : K[X] :=
        C (-3266600506727811954273705069/140737488355328) * X ^ 32
    + C (670422816146546371380282741/8796093022208 * a) * X ^ 30
    + C (-3644678897858203405791285555/17592186044416 * a ^ 2) * X ^ 28
    + C (-1766282168902090427938507185/8796093022208 * a ^ 3) * X ^ 26
    + C (-15378243241413106848935383515/35184372088832 * a ^ 4) * X ^ 24
    + C (-5644098597307201671774926043/8796093022208 * a ^ 5) * X ^ 22
    + C (-13285694149345790192967786693/17592186044416 * a ^ 6) * X ^ 20
    + C (-6315143846114450758127052105/8796093022208 * a ^ 7) * X ^ 18
    + C (-38956028852295002066521894695/70368744177664 * a ^ 8) * X ^ 16
    + C (-3041302219406641056996178425/8796093022208 * a ^ 9) * X ^ 14
    + C (-3055900320360989076483587493/17592186044416 * a ^ 10) * X ^ 12
    + C (-609294954777694254887225355/8796093022208 * a ^ 11) * X ^ 10
    + C (-754521299493815363853523995/35184372088832 * a ^ 12) * X ^ 8
    + C (-43748736823056540651480225/8796093022208 * a ^ 13) * X ^ 6
    + C (-14315663383220342181481875/17592186044416 * a ^ 14) * X ^ 4
    + C (-737186055238409606746875/8796093022208 * a ^ 15) * X ^ 2
    + C (-575440151532675686278125/140737488355328 * a ^ 16)

/-- Primitive `P₆` of the `Z₆` certificate on `b = 0`: `a^6 s₆ dx = r dx/y + d(P₆/y^15)`. -/
noncomputable def PS6 (a : K) : K[X] :=
        C (-435149/114688) * X ^ 22
    + C (-16100513/573440 * a) * X ^ 20
    + C (-30895579/344064 * a ^ 2) * X ^ 18
    + C (-2644367/16384 * a ^ 3) * X ^ 16
    + C (-2900337/16384 * a ^ 4) * X ^ 14
    + C (-41185573/344064 * a ^ 5) * X ^ 12
    + C (-34914671/1146880 * a ^ 6) * X ^ 10
    + C (-2422661/229376 * a ^ 7) * X ^ 8
    + C (1962971/114688 * a ^ 8) * X ^ 6
    + C (1511901/114688 * a ^ 9) * X ^ 4
    + C (169905/32768 * a ^ 10) * X ^ 2
    + C (82825/98304 * a ^ 11)

/-- Primitive `P₈` of the `Z₈` certificate on `b = 0`: `a^9 s₈ dx = r x dx/y + d(P₈/y^21)`. -/
noncomputable def PS8 (a : K) : K[X] :=
        C (-2822232963/10485760) * X ^ 32
    + C (-940744321/327680 * a) * X ^ 30
    + C (-1018826099643/73400320 * a ^ 2) * X ^ 28
    + C (-10519231953/262144 * a ^ 3) * X ^ 26
    + C (-403750358131/5242880 * a ^ 4) * X ^ 24
    + C (-134859524409/1310720 * a ^ 5) * X ^ 22
    + C (-102218612445/1048576 * a ^ 6) * X ^ 20
    + C (-51361665241/786432 * a ^ 7) * X ^ 18
    + C (-63268803931/2097152 * a ^ 8) * X ^ 16
    + C (-172770884413/20971520 * a ^ 9) * X ^ 14
    + C (-24729462833/12582912 * a ^ 10) * X ^ 12
    + C (27775371047/20971520 * a ^ 11) * X ^ 10
    + C (31824173999/20971520 * a ^ 12) * X ^ 8
    + C (13827178559/12582912 * a ^ 13) * X ^ 6
    + C (2082296685/4194304 * a ^ 14) * X ^ 4
    + C (538083225/4194304 * a ^ 15) * X ^ 2
    + C (1282031525/88080384 * a ^ 16)

/-- Primitive `P₁₀` of the `Z₁₀` certificate on `b = 0`: `a^11 s₁₀ dx = r dx/y + d(P₁₀/y^27)`. -/
noncomputable def PS10 (a : K) : K[X] :=
        C (5489151127005/738197504) * X ^ 40
    + C (73554625101867/738197504 * a) * X ^ 38
    + C (227982743474941/369098752 * a ^ 2) * X ^ 36
    + C (866019150883635/369098752 * a ^ 3) * X ^ 34
    + C (4500482979446475/738197504 * a ^ 4) * X ^ 32
    + C (8452721466465885/738197504 * a ^ 5) * X ^ 30
    + C (1342835132853501/83886080 * a ^ 6) * X ^ 28
    + C (1416654751458051/83886080 * a ^ 7) * X ^ 26
    + C (9943877762277795/738197504 * a ^ 8) * X ^ 24
    + C (5940830096326965/738197504 * a ^ 9) * X ^ 22
    + C (1298643316045005/369098752 * a ^ 10) * X ^ 20
    + C (8487716736540853/7381975040 * a ^ 11) * X ^ 18
    + C (1008350335384833/7381975040 * a ^ 12) * X ^ 16
    + C (160738533895569/738197504 * a ^ 13) * X ^ 14
    + C (88397099335377/369098752 * a ^ 14) * X ^ 12
    + C (179967029838687/738197504 * a ^ 15) * X ^ 10
    + C (127884714430329/738197504 * a ^ 16) * X ^ 8
    + C (2849076826965/33554432 * a ^ 17) * X ^ 6
    + C (922465039395/33554432 * a ^ 18) * X ^ 4
    + C (712700621775/134217728 * a ^ 19) * X ^ 2
    + C (1683480621875/3623878656 * a ^ 20)

/-- Primitive `P₁₂` of the `Z₁₂` certificate on `b = 0`: `a^14 s₁₂ dx = r x dx/y + d(P₁₂/y^33)`. -/
noncomputable def PS12 (a : K) : K[X] :=
        C (6803075635196649/4294967296) * X ^ 50
    + C (56692296959972075/2147483648 * a) * X ^ 48
    + C (3109005565284868593/15032385536 * a ^ 2) * X ^ 46
    + C (167240008340039222367/165356240896 * a ^ 3) * X ^ 44
    + C (51968694777267201711/15032385536 * a ^ 4) * X ^ 42
    + C (131740127449133592801/15032385536 * a ^ 5) * X ^ 40
    + C (256395824604134817981/15032385536 * a ^ 6) * X ^ 38
    + C (1173549856182359074339/45097156608 * a ^ 7) * X ^ 36
    + C (236730781289515501391/7516192768 * a ^ 8) * X ^ 34
    + C (65274755101409707009/2147483648 * a ^ 9) * X ^ 32
    + C (150566484666696054031/6442450944 * a ^ 10) * X ^ 30
    + C (30534905348131805169/2147483648 * a ^ 11) * X ^ 28
    + C (14494768233866661423/2147483648 * a ^ 12) * X ^ 26
    + C (5241273263482010877/2147483648 * a ^ 13) * X ^ 24
    + C (310145783599257367521/472446402560 * a ^ 14) * X ^ 22
    + C (4296559508773821759/42949672960 * a ^ 15) * X ^ 20
    + C (16076233661558021577/300647710720 * a ^ 16) * X ^ 18
    + C (15526163554394695563/300647710720 * a ^ 17) * X ^ 16
    + C (10000733338059359901/150323855360 * a ^ 18) * X ^ 14
    + C (1895529722893592701/30064771072 * a ^ 19) * X ^ 12
    + C (1332575673117931467/30064771072 * a ^ 20) * X ^ 10
    + C (689670289748298879/30064771072 * a ^ 21) * X ^ 8
    + C (512257378596158505/60129542144 * a ^ 22) * X ^ 6
    + C (18499672033146075/8589934592 * a ^ 23) * X ^ 4
    + C (2856458099153625/8589934592 * a ^ 24) * X ^ 2
    + C (2239646759308375/94489280512 * a ^ 25)

/-- Primitive `P₁₄` of the `Z₁₄` certificate on `b = 0`: `a^16 s₁₄ dx = r dx/y + d(P₁₄/y^39)`. -/
noncomputable def PS14 (a : K) : K[X] :=
        C (-14224761286783365675/137438953472) * X ^ 58
    + C (-275960368963597294095/137438953472 * a) * X ^ 56
    + C (-2538645730981271327465/137438953472 * a ^ 2) * X ^ 54
    + C (-191382783304640758464585/1786706395136 * a ^ 3) * X ^ 52
    + C (-15085777719965723514975/34359738368 * a ^ 4) * X ^ 50
    + C (-46446076936451498084275/34359738368 * a ^ 5) * X ^ 48
    + C (-111410572889866648167777/34359738368 * a ^ 6) * X ^ 46
    + C (-213118490927613585505989/34359738368 * a ^ 7) * X ^ 44
    + C (-660047233350126717170509/68719476736 * a ^ 8) * X ^ 42
    + C (-835046512259993765461065/68719476736 * a ^ 9) * X ^ 40
    + C (-867096634166102881420215/68719476736 * a ^ 10) * X ^ 38
    + C (-739492687044663859154099/68719476736 * a ^ 11) * X ^ 36
    + C (-258155155735938343256379/34359738368 * a ^ 12) * X ^ 34
    + C (-146456139435473086438047/34359738368 * a ^ 13) * X ^ 32
    + C (-66653358293960666216525/34359738368 * a ^ 14) * X ^ 30
    + C (-23850093424930267473825/34359738368 * a ^ 15) * X ^ 28
    + C (-3342768382039901170002297/17867063951360 * a ^ 16) * X ^ 26
    + C (-58042814731850325822403/1374389534720 * a ^ 17) * X ^ 24
    + C (2470861801622579924139/343597383680 * a ^ 18) * X ^ 22
    + C (478453100562516320967/34359738368 * a ^ 19) * X ^ 20
    + C (18811181042676026165653/824633720832 * a ^ 20) * X ^ 18
    + C (36616421538492252326881/1374389534720 * a ^ 21) * X ^ 16
    + C (8250213755251914384673/343597383680 * a ^ 22) * X ^ 14
    + C (17286795946748020537237/1030792151040 * a ^ 23) * X ^ 12
    + C (2480541758885357401643/274877906944 * a ^ 24) * X ^ 10
    + C (1011307177387171533425/274877906944 * a ^ 25) * X ^ 8
    + C (453972921952589119925/412316860416 * a ^ 26) * X ^ 6
    + C (31398486992397786825/137438953472 * a ^ 27) * X ^ 4
    + C (8080659464058482625/274877906944 * a ^ 28) * X ^ 2
    + C (6320791709083309375/3573412790272 * a ^ 29)

/-- Primitive `P₁₆` of the `Z₁₆` certificate on `b = 0`: `a^19 s₁₆ dx = r x dx/y + d(P₁₆/y^45)`. -/
noncomputable def PS16 (a : K) : K[X] :=
        C (-511262934291594761018976387/11434920928870400) * X ^ 68
    + C (-2897156627652370312440866193/2858730232217600 * a) * X ^ 66
    + C (-125551569149607342027374344179/11434920928870400 * a ^ 2) * X ^ 64
    + C (-21625758142697716060244234967/285873023221760 * a ^ 3) * X ^ 62
    + C (-4254010829851514076103249772589/11434920928870400 * a ^ 4) * X ^ 60
    + C (-3971675338985337942029160480237/2858730232217600 * a ^ 5) * X ^ 58
    + C (-3599817180079941000654511595481/879609302220800 * a ^ 6) * X ^ 56
    + C (-3483913283179981614285822228653/357341279027200 * a ^ 7) * X ^ 54
    + C (-1680617817500395518795523380831/87960930222080 * a ^ 8) * X ^ 52
    + C (-44544784653408161808587739347433/1429365116108800 * a ^ 9) * X ^ 50
    + C (-243779316760465942870752167611551/5717460464435200 * a ^ 10) * X ^ 48
    + C (-35136951953337812952801897588657/714682558054400 * a ^ 11) * X ^ 46
    + C (-273741707481265154034234164162637/5717460464435200 * a ^ 12) * X ^ 44
    + C (-11253366815296840977982451901381/285873023221760 * a ^ 13) * X ^ 42
    + C (-155795029768993850935413887749653/5717460464435200 * a ^ 14) * X ^ 40
    + C (-5643523680860868946941056013909/357341279027200 * a ^ 15) * X ^ 38
    + C (-86873584194156468230768228122063/11434920928870400 * a ^ 16) * X ^ 36
    + C (-8559613111247354574217013246109/2858730232217600 * a ^ 17) * X ^ 34
    + C (-2169805407771207742857570935763/2286984185774080 * a ^ 18) * X ^ 32
    + C (-412458375123629527220670207009/1759218604441600 * a ^ 19) * X ^ 30
    + C (-1039299854174797092350366408319/22869841857740800 * a ^ 20) * X ^ 28
    + C (-1573154973808982587322600553/1759218604441600 * a ^ 21) * X ^ 26
    + C (104195727248869726078629352017/22869841857740800 * a ^ 22) * X ^ 24
    + C (8925417987451530229175351463/914793674309632 * a ^ 23) * X ^ 22
    + C (61318267908023495657895224499/4573968371548160 * a ^ 24) * X ^ 20
    + C (13337312359837764488997521127/914793674309632 * a ^ 25) * X ^ 18
    + C (11587515618963746381450962599/914793674309632 * a ^ 26) * X ^ 16
    + C (619855533510525773379372213/70368744177664 * a ^ 27) * X ^ 14
    + C (343453076043489358238644389/70368744177664 * a ^ 28) * X ^ 12
    + C (149866851878040313816149285/70368744177664 * a ^ 29) * X ^ 10
    + C (50437377978925212040267845/70368744177664 * a ^ 30) * X ^ 8
    + C (12645538508832766717449825/70368744177664 * a ^ 31) * X ^ 6
    + C (2225803294310420068880625/70368744177664 * a ^ 32) * X ^ 4
    + C (245576986078451869490625/70368744177664 * a ^ 33) * X ^ 2
    + C (38362676768845045751875/211106232532992 * a ^ 34)

/-- The WKB numerators on `b = 0`: `wkbSlice a n = N_n` for `n ≤ 16`, with `N₀ = 1`
(`s₀ = N₀ y`). -/
noncomputable def wkbSlice (a : K) : ℕ → K[X]
  | 0 => 1
  | 1 => NS1 a
  | 2 => NS2 a
  | 3 => NS3 a
  | 4 => NS4 a
  | 5 => NS5 a
  | 6 => NS6 a
  | 7 => NS7 a
  | 8 => NS8 a
  | 9 => NS9 a
  | 10 => NS10 a
  | 11 => NS11 a
  | 12 => NS12 a
  | 13 => NS13 a
  | 14 => NS14 a
  | 15 => NS15 a
  | 16 => NS16 a
  | _ => 0

end Data

section Riccati

variable {K : Type*} [Field K] [CharZero K] (a : K)

/-- `N₁` on `b = 0` is `QuantumPeriods.N1`. -/
theorem NS1_eq : NS1 a = N1 a := by
  apply Polynomial.funext; intro x
  simp [NS1, N1]
  ring

/-- `N₂` on `b = 0` is `QuantumPeriods.N2` at `b = 0`. -/
theorem NS2_eq : NS2 a = N2 a 0 := by
  apply Polynomial.funext; intro x
  simp [NS2, N2]
  ring

/-- `N₃` on `b = 0` is `QuantumPeriods.N3` at `b = 0`. -/
theorem NS3_eq : NS3 a = N3 a 0 := by
  apply Polynomial.funext; intro x
  simp [NS3, N3]
  ring

/-- `N₄` on `b = 0` is `QuantumPeriods.N4` at `b = 0`. -/
theorem NS4_eq : NS4 a = N4 a 0 := by
  apply Polynomial.funext; intro x
  simp [NS4, N4]
  ring

/-- Order `ħ¹` on `b = 0`: `2 N₁ = −(½ Q')`.

v3: l. 5280–5283 -/
theorem riccati_NS1 : C 2 * NS1 a = -gdOp a 0 (-1) 1 := by
  apply Polynomial.funext; intro x
  simp [NS1, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ²` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS2 :
    C 2 * NS2 a = -gdOp a 0 2 (NS1 a)
      - (NS1 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ³` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS3 :
    C 2 * NS3 a = -gdOp a 0 5 (NS2 a)
      - (NS1 a * NS2 a + NS2 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁴` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS4 :
    C 2 * NS4 a = -gdOp a 0 8 (NS3 a)
      - (NS1 a * NS3 a + NS2 a * NS2 a + NS3 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁵` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS5 :
    C 2 * NS5 a = -gdOp a 0 11 (NS4 a)
      - (NS1 a * NS4 a + NS2 a * NS3 a + NS3 a * NS2 a + NS4 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁶` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS6 :
    C 2 * NS6 a = -gdOp a 0 14 (NS5 a)
      - (NS1 a * NS5 a + NS2 a * NS4 a + NS3 a * NS3 a + NS4 a * NS2 a + NS5 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁷` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS7 :
    C 2 * NS7 a = -gdOp a 0 17 (NS6 a)
      - (NS1 a * NS6 a + NS2 a * NS5 a + NS3 a * NS4 a + NS4 a * NS3 a + NS5 a * NS2 a +
        NS6 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁸` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS8 :
    C 2 * NS8 a = -gdOp a 0 20 (NS7 a)
      - (NS1 a * NS7 a + NS2 a * NS6 a + NS3 a * NS5 a + NS4 a * NS4 a + NS5 a * NS3 a +
        NS6 a * NS2 a + NS7 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁹` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS9 :
    C 2 * NS9 a = -gdOp a 0 23 (NS8 a)
      - (NS1 a * NS8 a + NS2 a * NS7 a + NS3 a * NS6 a + NS4 a * NS5 a + NS5 a * NS4 a +
        NS6 a * NS3 a + NS7 a * NS2 a + NS8 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ¹⁰` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS10 :
    C 2 * NS10 a = -gdOp a 0 26 (NS9 a)
      - (NS1 a * NS9 a + NS2 a * NS8 a + NS3 a * NS7 a + NS4 a * NS6 a + NS5 a * NS5 a +
        NS6 a * NS4 a + NS7 a * NS3 a + NS8 a * NS2 a + NS9 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ¹¹` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS11 :
    C 2 * NS11 a = -gdOp a 0 29 (NS10 a)
      - (NS1 a * NS10 a + NS2 a * NS9 a + NS3 a * NS8 a + NS4 a * NS7 a + NS5 a * NS6 a +
        NS6 a * NS5 a + NS7 a * NS4 a + NS8 a * NS3 a + NS9 a * NS2 a + NS10 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ¹²` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS12 :
    C 2 * NS12 a = -gdOp a 0 32 (NS11 a)
      - (NS1 a * NS11 a + NS2 a * NS10 a + NS3 a * NS9 a + NS4 a * NS8 a + NS5 a * NS7 a +
        NS6 a * NS6 a + NS7 a * NS5 a + NS8 a * NS4 a + NS9 a * NS3 a + NS10 a * NS2 a +
        NS11 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, NS12, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ¹³` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS13 :
    C 2 * NS13 a = -gdOp a 0 35 (NS12 a)
      - (NS1 a * NS12 a + NS2 a * NS11 a + NS3 a * NS10 a + NS4 a * NS9 a + NS5 a * NS8 a +
        NS6 a * NS7 a + NS7 a * NS6 a + NS8 a * NS5 a + NS9 a * NS4 a + NS10 a * NS3 a +
        NS11 a * NS2 a + NS12 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, NS12, NS13, gdOp, cubic,
    derivative_pow]
  ring

/-- Order `ħ¹⁴` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS14 :
    C 2 * NS14 a = -gdOp a 0 38 (NS13 a)
      - (NS1 a * NS13 a + NS2 a * NS12 a + NS3 a * NS11 a + NS4 a * NS10 a + NS5 a * NS9 a +
        NS6 a * NS8 a + NS7 a * NS7 a + NS8 a * NS6 a + NS9 a * NS5 a + NS10 a * NS4 a +
        NS11 a * NS3 a + NS12 a * NS2 a + NS13 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, NS12, NS13, NS14, gdOp, cubic,
    derivative_pow]
  ring

/-- Order `ħ¹⁵` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS15 :
    C 2 * NS15 a = -gdOp a 0 41 (NS14 a)
      - (NS1 a * NS14 a + NS2 a * NS13 a + NS3 a * NS12 a + NS4 a * NS11 a + NS5 a * NS10 a +
        NS6 a * NS9 a + NS7 a * NS8 a + NS8 a * NS7 a + NS9 a * NS6 a + NS10 a * NS5 a +
        NS11 a * NS4 a + NS12 a * NS3 a + NS13 a * NS2 a + NS14 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, NS12, NS13, NS14, NS15, gdOp,
    cubic, derivative_pow]
  ring

/-- Order `ħ¹⁶` on `b = 0`.

v3: l. 5280–5283 -/
theorem riccati_NS16 :
    C 2 * NS16 a = -gdOp a 0 44 (NS15 a)
      - (NS1 a * NS15 a + NS2 a * NS14 a + NS3 a * NS13 a + NS4 a * NS12 a + NS5 a * NS11 a +
        NS6 a * NS10 a + NS7 a * NS9 a + NS8 a * NS8 a + NS9 a * NS7 a + NS10 a * NS6 a +
        NS11 a * NS5 a + NS12 a * NS4 a + NS13 a * NS3 a + NS14 a * NS2 a + NS15 a * NS1 a) := by
  apply Polynomial.funext; intro x
  simp [NS1, NS2, NS3, NS4, NS5, NS6, NS7, NS8, NS9, NS10, NS11, NS12, NS13, NS14, NS15, NS16, gdOp,
    cubic, derivative_pow]
  ring

-- 16 cases, each unfolding the 17-arm `wkbSlice` match on numerals
set_option maxHeartbeats 1000000 in
/-- The Riccati/WKB recursion on `b = 0` through `ħ¹⁶`: for `1 ≤ n ≤ 16`,
`2 N_n = −(N_{n−1}' Q − ((3n−4)/2) N_{n−1} Q') − ∑_{i=1}^{n−1} N_i N_{n−i}` with `N₀ = 1`,
i.e. `s_{n−1}' + ∑_{i=0}^{n} s_i s_{n−i} = 0` for `s_n = N_n / y^{3n−1}`.

v3: l. 5280–5283 -/
theorem riccati_slice (n : ℕ) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    C 2 * wkbSlice a n = -gdOp a 0 (3 * (n : K) - 4) (wkbSlice a (n - 1))
      - ∑ i ∈ Finset.range (n - 1), wkbSlice a (i + 1) * wkbSlice a (n - 1 - i) := by
  interval_cases n
  · rw [show (3 * ((1 : ℕ) : K) - 4) = -1 by norm_num]
    simp only [wkbSlice, Finset.sum_range_zero, Nat.reduceSub]
    linear_combination riccati_NS1 a
  · rw [show (3 * ((2 : ℕ) : K) - 4) = 2 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS2 a
  · rw [show (3 * ((3 : ℕ) : K) - 4) = 5 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS3 a
  · rw [show (3 * ((4 : ℕ) : K) - 4) = 8 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS4 a
  · rw [show (3 * ((5 : ℕ) : K) - 4) = 11 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS5 a
  · rw [show (3 * ((6 : ℕ) : K) - 4) = 14 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS6 a
  · rw [show (3 * ((7 : ℕ) : K) - 4) = 17 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS7 a
  · rw [show (3 * ((8 : ℕ) : K) - 4) = 20 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS8 a
  · rw [show (3 * ((9 : ℕ) : K) - 4) = 23 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS9 a
  · rw [show (3 * ((10 : ℕ) : K) - 4) = 26 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS10 a
  · rw [show (3 * ((11 : ℕ) : K) - 4) = 29 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS11 a
  · rw [show (3 * ((12 : ℕ) : K) - 4) = 32 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS12 a
  · rw [show (3 * ((13 : ℕ) : K) - 4) = 35 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS13 a
  · rw [show (3 * ((14 : ℕ) : K) - 4) = 38 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS14 a
  · rw [show (3 * ((15 : ℕ) : K) - 4) = 41 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS15 a
  · rw [show (3 * ((16 : ℕ) : K) - 4) = 44 by norm_num]
    simp only [wkbSlice, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination riccati_NS16 a

end Riccati

section Certificates

variable {K : Type*} [Field K] [CharZero K] (a : K)

/-- Griffiths–Dwork certificate for `Z₆` on `b = 0`:
`a⁶ N₆ = r₆ Q⁸ + P₆' Q − (15/2) P₆ Q'`, `r₆ = −435149/229376`; i.e.
`a⁶ s₆ dx = r₆ dx/y + d(P₆/y¹⁵)`.

v3: l. 5280–5285 -/
theorem Z6_slice_certificate :
    C (a ^ 6) * NS6 a = C (-435149/229376) * cubic a 0 ^ 8 + gdOp a 0 15 (PS6 a) := by
  apply Polynomial.funext; intro x
  simp [NS6, PS6, gdOp, cubic, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₈` on `b = 0`:
`a⁹ N₈ = r₈ x Q¹¹ + P₈' Q − (21/2) P₈ Q'`, `r₈ = 2822232963/20971520`; i.e.
`a⁹ s₈ dx = r₈ x dx/y + d(P₈/y²¹)`.

v3: l. 5280–5285 -/
theorem Z8_slice_certificate :
    C (a ^ 9) * NS8 a
      = C (2822232963/20971520) * X * cubic a 0 ^ 11 + gdOp a 0 21 (PS8 a) := by
  apply Polynomial.funext; intro x
  simp [NS8, PS8, gdOp, cubic, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₁₀` on `b = 0`:
`a¹¹ N₁₀ = r₁₀ Q¹⁴ + P₁₀' Q − (27/2) P₁₀ Q'`, `r₁₀ = 5489151127005/1476395008`.

v3: beyond (cf. l. 5280–5285) -/
theorem Z10_slice_certificate :
    C (a ^ 11) * NS10 a
      = C (5489151127005/1476395008) * cubic a 0 ^ 14 + gdOp a 0 27 (PS10 a) := by
  apply Polynomial.funext; intro x
  simp [NS10, PS10, gdOp, cubic, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₁₂` on `b = 0`:
`a¹⁴ N₁₂ = r₁₂ x Q¹⁷ + P₁₂' Q − (33/2) P₁₂ Q'`, `r₁₂ = −6803075635196649/8589934592`.

v3: beyond (cf. l. 5280–5285) -/
theorem Z12_slice_certificate :
    C (a ^ 14) * NS12 a
      = C (-6803075635196649/8589934592) * X * cubic a 0 ^ 17 + gdOp a 0 33 (PS12 a) := by
  apply Polynomial.funext; intro x
  simp [NS12, PS12, gdOp, cubic, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₁₄` on `b = 0`:
`a¹⁶ N₁₄ = r₁₄ Q²⁰ + P₁₄' Q − (39/2) P₁₄ Q'`, `r₁₄ = −14224761286783365675/274877906944`.

v3: beyond (cf. l. 5280–5285) -/
theorem Z14_slice_certificate :
    C (a ^ 16) * NS14 a
      = C (-14224761286783365675/274877906944) * cubic a 0 ^ 20 + gdOp a 0 39 (PS14 a) := by
  apply Polynomial.funext; intro x
  simp [NS14, PS14, gdOp, cubic, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₁₆` on `b = 0`:
`a¹⁹ N₁₆ = r₁₆ x Q²³ + P₁₆' Q − (45/2) P₁₆ Q'`,
`r₁₆ = 511262934291594761018976387/22869841857740800`.

v3: beyond (cf. l. 5176–5179; l. 5280–5285) -/
theorem Z16_slice_certificate :
    C (a ^ 19) * NS16 a
      = C (511262934291594761018976387/22869841857740800) * X * cubic a 0 ^ 23
        + gdOp a 0 45 (PS16 a) := by
  apply Polynomial.funext; intro x
  simp [NS16, PS16, gdOp, cubic, derivative_pow]
  ring

end Certificates

section Periods

open Periods

variable {Q : ℂ[X]} {U : Set ℂ} (B : Branch Q U)

/-- From a Griffiths–Dwork certificate to periods: if
`k N = (α + β x) Q^{p+1} + P' Q − ((2p+1)/2) P Q'`, then
`k ∮_γ N dz/y^{2p+3} = α ∮_γ dz/y + β ∮_γ z dz/y` for every closed `C¹` path `γ` in `U`. -/
theorem period_of_certificate (a b : ℂ) (hQ : Q = cubic a b) (c : ClosedPath U)
    (k α β : ℂ) (N P : ℂ[X]) (p : ℕ)
    (h : C k * N = (C α + C β * X) * cubic a b ^ (p + 1)
      + gdOp a b ((2 * p + 1 : ℕ) : ℂ) P) :
    k * pathIntegral c (fun z ↦ N.eval z / B.y z ^ (2 * p + 3))
      = α * pathIntegral c (fun z ↦ 1 / B.y z) + β * pathIntegral c (fun z ↦ z / B.y z) := by
  refine period_reduction B a b hQ c k α β N P (2 * p + 3) (2 * p) fun z hz ↦ ?_
  have hc := congrArg (eval z) h
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow] at hc
  have hy := B.ne_zero z hz
  have hsq := B.sq z hz
  subst hQ
  rw [← hsq] at hc
  calc k * (N.eval z / B.y z ^ (2 * p + 3)) = (k * N.eval z) / B.y z ^ (2 * p + 3) := by ring
    _ = (α + β * z) * (B.y z ^ 2) ^ (p + 1) / B.y z ^ (2 * p + 3)
        + (gdOp a b ((2 * p + 1 : ℕ) : ℂ) P).eval z / B.y z ^ (2 * p + 3) := by
          rw [hc, add_div]
    _ = _ := by
      congr 1
      rw [div_eq_div_iff (pow_ne_zero _ hy) hy]
      ring

/-- **`Z₆` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₆ dz = r₆ a^{−6} ∮_γ dz/y` with `r₆ = −435149/229376`,
for any branch and closed path.

v3-note: the printed value `K₆ = −7.0347267521… (1 − i)` follows with
`A(γ₋) = e^{−iπ/4} B(1/4, 1/2)` at `a = 1`; that evaluation of the slice
period is not part of this statement (see `SliceBetaPeriods.K6_eq`).

v3: l. 5280–5285 -/
theorem Z6_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS6 a).eval z / B.y z ^ 17)
      = -435149/229376 / a ^ 6 * pathIntegral c (fun z ↦ 1 / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 6) (-435149/229376) 0
    (NS6 a) (PS6 a) 7 (by rw [Z6_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

/-- **`Z₈` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₈ dz = r₈ a^{−9} ∮_γ z dz/y` with `r₈ = 2822232963/20971520`,
for any branch and closed path.

v3-note: the printed value `K₈ = −228.0266470518… (1 + i)` follows with
`B(γ₋) = −e^{iπ/4} B(3/4, 1/2)` at `a = 1`; that evaluation of the slice
period is not part of this statement (see `SliceBetaPeriods.K8_eq`).

v3: l. 5280–5285 -/
theorem Z8_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS8 a).eval z / B.y z ^ 23)
      = 2822232963/20971520 / a ^ 9 * pathIntegral c (fun z ↦ z / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 9) 0 (2822232963/20971520)
    (NS8 a) (PS8 a) 10 (by rw [Z8_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

/-- **`Z₁₀` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₁₀ dz = r₁₀ a^{−11} ∮_γ dz/y` with `r₁₀ = 5489151127005/1476395008`,
for any branch and closed path.

v3: beyond (cf. l. 5280–5285) -/
theorem Z10_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS10 a).eval z / B.y z ^ 29)
      = 5489151127005/1476395008 / a ^ 11 * pathIntegral c (fun z ↦ 1 / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 11) (5489151127005/1476395008) 0
    (NS10 a) (PS10 a) 13 (by rw [Z10_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

/-- **`Z₁₂` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₁₂ dz = r₁₂ a^{−14} ∮_γ z dz/y` with `r₁₂ = −6803075635196649/8589934592`,
for any branch and closed path.

v3: beyond (cf. l. 5280–5285) -/
theorem Z12_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS12 a).eval z / B.y z ^ 35)
      = -6803075635196649/8589934592 / a ^ 14 * pathIntegral c (fun z ↦ z / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 14) 0 (-6803075635196649/8589934592)
    (NS12 a) (PS12 a) 16 (by rw [Z12_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

/-- **`Z₁₄` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₁₄ dz = r₁₄ a^{−16} ∮_γ dz/y` with `r₁₄ = −14224761286783365675/274877906944`,
for any branch and closed path.

v3: beyond (cf. l. 5280–5285) -/
theorem Z14_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS14 a).eval z / B.y z ^ 41)
      = -14224761286783365675/274877906944 / a ^ 16 * pathIntegral c (fun z ↦ 1 / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 16) (-14224761286783365675/274877906944) 0
    (NS14 a) (PS14 a) 19 (by rw [Z14_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

/-- **`Z₁₆` on the symmetric slice at the level of periods**: for `Q = x³ + ax`, `a ≠ 0`,
`∮_γ s₁₆ dz = r₁₆ a^{−19} ∮_γ z dz/y` with `r₁₆ = 511262934291594761018976387/22869841857740800`,
for any branch and closed path.

v3: beyond (cf. l. 5176–5179; l. 5280–5285) -/
theorem Z16_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (NS16 a).eval z / B.y z ^ 47)
      = 511262934291594761018976387/22869841857740800 / a ^ 19
        * pathIntegral c (fun z ↦ z / B.y z) := by
  have h := period_of_certificate B a 0 hQ c (a ^ 19) 0
    (511262934291594761018976387/22869841857740800) (NS16 a) (PS16 a) 22
    (by rw [Z16_slice_certificate]; norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ha)]
  linear_combination h

end Periods

end K3Atoms.QuantumPeriodsHigher
