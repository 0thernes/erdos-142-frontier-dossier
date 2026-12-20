# Data Preservation, Backups & Offsite Mirrors (`A35`)

## Offsite Immutable Mirrors
1. **Primary Git Remote:** `https://github.com/0thernes/erdos-142-frontier-dossier` (annotated semantic release tags `v1.0.0` through `v2.0.0`).
2. **Software Heritage Archive:** Public archival snapshots persisted via the Software Heritage Save Code Now API (e.g., `v1.9.1` save request `2719852`, immutable Snapshot SWHID `swh:1:snp:1e7195a6994a83a78789f846773f2b174bb09bca`; refreshed on every release).
3. **Master Research Archive (`0thernes-research-archive`):** Registered as Tier-I entry **`0TH-2026-030`** with pinned Git submodule commit, frozen PDF copy, SHA-256 digest audit, and live **DigiCert RFC 3161** cryptographic timestamp (`data/RELEASE_FREEZE.sha256.tsr`).

## Local Offline Bundle Backup
Create a complete, verifiable single-file Git archive (`git bundle`) at any time:

```bash
git bundle create ../erdos-142-frontier-dossier-backup.bundle --all
git bundle verify ../erdos-142-frontier-dossier-backup.bundle
```

## Zenodo GitHub releases

The Zenodo integration uses `.zenodo.json` when present. Its keys override release metadata. Keep the release version, DOI and publication date out of that shared template. Verify the deposited files and their association with the release independently before updating the primary citation. A study tag can have a separate deposit even when `VERSION` stays the same.

The [citation guide](DOSSIER_CITATION.md) gives the version and collection identifiers, replay instructions and evidence limits. Run `python3 -B scripts/check_release_metadata.py` before release. The [historical errata](../ERRATA.md) document the affected 12 December deposits. Source edits cannot repair an already published record.

## Binary Certificate Handling
Compressed binary D-flow certificates (`*.ap3`, `*.ap3w`, `*.ap4`) are marked `binary` in `.gitattributes` to prevent CRLF corruption across Windows and Linux checkouts; text artifacts enforce LF line endings so `sha256sum -c CHECKSUMS.sha256` and `sha256sum -c data/MANIFEST.sha256` match identically across platforms.
