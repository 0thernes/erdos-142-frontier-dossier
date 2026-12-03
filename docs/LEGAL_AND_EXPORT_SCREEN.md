# Legal Hygiene, Licensing & Export-Control Self-Screen (Playbook v1.3 Items 24, 35, 37)

**Date:** December 3, 2026 (`v2.1.0`)  
**Responsible Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)

## 1. Export-Control Self-Screen (EAR / ITAR)
- **Classification:** Pure fundamental mathematical research in additive combinatorics, Ramsey theory, formal theorem proving (Lean 4), and convex optimization, published openly in a public GitHub repository with no access restrictions.
- **Publicly Available / Fundamental Research Exemption:** Qualifies as publicly available fundamental research under U.S. Export Administration Regulations (15 CFR §734.3(b)(3) and §734.8).
- **Zero Restricted Cryptography or Controlled Technology:** Contains zero encryption algorithms, zero cryptanalytic exploits, zero defense/munitions software (ITAR), and zero proprietary or restricted third-party data. SHA-256 hashing is invoked solely via standard OS/Python library integrity verification (`sha256sum` / `hashlib`).

## 2. Legal-Entity Attribution Hygiene (Playbook v1.3 Finding 1)
- All public headers, `CITATION.cff`, manuscripts (`paper/`), and archive records strictly attribute authorship to **Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, research handle `0thernes`)** with **zero** unformed `"0thernes LLC"` entity assertions (verified automatically in CI by `scripts/lint_math_prose.py`).

## 3. Licensing & SPDX Boundaries (`THIRD_PARTY_NOTICES.md`)
- **Original Source Code & Lean Proofs:** Apache-2.0 (`LICENSE`).
- **Original White Paper Text & Documentation:** CC BY 4.0.
- **OEIS Reference Sequences (`A003002`–`A003005`, `A051013`, `A262347`, `A304884`, `A334187`):** Strictly attributed under **CC BY-SA 4.0** per OEIS End-User License Agreement; never relicensed as Apache-2.0.
