# Citing the Dossier

Archive check performed on 20 December 2026. The repository contains later research than the version named in [CITATION.cff](../CITATION.cff). Cite each study at the revision that supplied its evidence.

## Choosing an identifier

* **Version 2.7.0.** Alexander Stephen Donahue, *Erdős #142 Frontier Dossier — constructions, stability and verification*, 15 December 2026. [DOI 10.5281/zenodo.25240532](https://doi.org/10.5281/zenodo.25240532) identifies the [tagged release](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/v2.7.0) at [2a594082](https://github.com/0thernes/erdos-142-frontier-dossier/tree/2a5940823296d92ea611b0e8f6a508f7e348333d). The archive contains 1,577 files.
* **Later studies.** Cite a study-specific release when available. Otherwise include the title, repository path and full commit identifier. A repository-wide version string alone cannot distinguish successive studies.
* **Collection.** [DOI 10.5281/zenodo.24851291](https://doi.org/10.5281/zenodo.24851291) groups deposits and may resolve to a study release. Use a version DOI for an exact archive.
* **Deposit labelled v2.7.1.** [DOI 10.5281/zenodo.25245776](https://doi.org/10.5281/zenodo.25245776) contains 1,626 files matching [cb86854a](https://github.com/0thernes/erdos-142-frontier-dossier/tree/cb86854a1da7daf6e359b4128ea9b7623052d193). Its internal `VERSION` says 2.7.0. The public remote had no tag or GitHub release named v2.7.1 at inspection. Retain both identifiers when discussing this discrepancy.

## Reproduce the archive comparison

From a full clone, run the following with Python 3.11 or newer and Git. The default command downloads the two public ZIP files from Zenodo, about 52 MB in total. To check saved copies offline, supply their paths in the order shown.

```sh
python3 -B scripts/check_citation_archives.py
python3 -B scripts/check_citation_archives.py v2.7.0.zip v2.7.1.zip
```

The [comparison script](../scripts/check_citation_archives.py) pins the archive SHA-256 values, checks the Git revision recorded in each ZIP comment and verifies the exact relative file names and file bytes against the corresponding Git objects. It rejects duplicate file entries and missing revisions. An archive's top-level directory can use a short tag object ID different from the commit in the ZIP comment. The check uses the full commit.

This comparison covers file contents. It does not certify file permissions, the author's identity, the mathematical results, peer review or any later revision. The offline [metadata check](../scripts/check_release_metadata.py) enforces citation consistency against stored pins. It cannot verify the state of a live registry. Historical label errors are recorded in the [errata](../ERRATA.md).
