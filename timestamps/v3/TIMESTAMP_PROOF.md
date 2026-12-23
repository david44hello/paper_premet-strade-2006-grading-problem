# Cryptographic Timestamp Proof — paper_premet-strade-2006-grading-problem (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_premet-strade-2006-grading-problem (v3)`
- **Proof Package Generated:** `2026-12-23 17:00:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fd9afeca7b96379f49645dcb3db05f1537581ff2b1aa635caa3299caba4c9342`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:00:15 UTC** (signed by DigiCert, serial `0xD8FF09FDB5EF8FB350FA0580E545E68E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `premet_strade_grading_v3.pdf` | 830,648 | `c7cf1d464a138676e10d988a46f1a4dfa2e224a113634fea0364a3ee6b9fe817` |
| `premet_strade_grading_v3.tex` | 149,346 | `ba7b5e6ec8a81b7d8a9c2f0491ab525f5856c1e4070198c41ea3f10f1e3ca15d` |
| `premet_strade_grading_v3_source.zip` | 45,087 | `626ccc92f43e2a2f477040d47664de7ff03b115f74342e024602deb5b4fcb3ec` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fd9afeca7b96379f49645dcb3db05f1537581ff2b1aa635caa3299caba4c9342`) at **`2026-12-23 17:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `premet_strade_grading_v3.pdf.tsr` certifies `premet_strade_grading_v3.pdf` (SHA-256 `c7cf1d464a138676e10d988a46f1a4dfa2e224a113634fea0364a3ee6b9fe817`) at **`2026-12-23 17:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fd9afeca7b96379f49645dcb3db05f1537581ff2b1aa635caa3299caba4c9342`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `premet_strade_grading_v3.pdf.ots` certifies `premet_strade_grading_v3.pdf` (SHA-256 `c7cf1d464a138676e10d988a46f1a4dfa2e224a113634fea0364a3ee6b9fe817`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25574253
- **GitHub:** https://github.com/david44hello/paper_premet-strade-2006-grading-problem/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25574253`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_premet-strade-2006-grading-problem/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_premet-strade-2006-grading-problem`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_premet-strade-2006-grading-problem (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `premet_strade_grading_v3.pdf` and `premet_strade_grading_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
