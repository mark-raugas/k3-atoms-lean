# disc-M: the disc in the set M

Ball arithmetic (python-flint Arb). Run from any directory with `python -I`.

| File | Supports |
|---|---|
| `series_z.py` | Taylor coefficients of the periods with tail bounds (imported); proof of Lemma C.29. |
| `disc_cert.py` | Lemma C.29: checks C1, C2 on the circle; `--sharp` for the sign change on [0.3522, 0.3523]. C3-C5 are further checks, not used in the paper. |
| `disc_cert.json` | Certificate at rho = 0.3522 (Lemma C.29(a)). |
| `rates_r0.05.json`, `rates_r0.1.json`, `rates_r0.2.json`, `eta_r0.3.json` | Output of `disc_cert.py` at the smaller radii. These runs give weaker bounds than the printed eta(r). |
| `small_s.py`, `small_s.json` | Coefficient majorants for small varsigma (supplementary; Lemma C.29, Lemma C.28). |
| `eta/eta_disc.py`, `eta/eta_series.py` | **The printed eta(r) of Lemma C.29(b) come from `eta/eta_disc.py eta`**: the same ball-arithmetic enclosures on a finer subdivision of each circle \|varsigma\| = r (3354 pieces at r = 0.3522, about 25 s per circle). Also an independent recertification of Lemma C.29(a) (`circle`, `sharp`), written without reusing `series_z.py`; `misc` prints A_+(0.2)/pi. |
| `eta/eta_tight_r*.json` | Certificates of eta(r), r = 0.05, 0.1, 0.2, 0.3, 0.3522 (Lemma C.29(b)), as printed by `eta/eta_disc.py eta --rho r --target eta(r)`. |

```
python -I disc_cert.py --sharp
python -I eta/eta_disc.py circle --rho 0.3522 --jobs 8
python -I eta/eta_disc.py eta --rho 0.3522 --target 1.1694 --jobs 8
python -I eta/eta_disc.py misc --jobs 8
```
