# certchain: residual identity and trajectory tails

| File | Supports |
|---|---|
| `residual_identity.py` | Lemma C.34, by exact polynomial arithmetic (FLINT). `--dcert` compares with `../cap/dcert.py` (needs SymPy). |
| `residual_data.json` | The polynomials H and N (N has the 117 terms of Lemma C.34). |
| `tail_cert.py` | Lemma C.35 and the constants used in Lemma C.36; replays `../cap-effective/cert_V.json`. |

```
python -I residual_identity.py
python -I residual_identity.py --dcert
python -I tail_cert.py
```
