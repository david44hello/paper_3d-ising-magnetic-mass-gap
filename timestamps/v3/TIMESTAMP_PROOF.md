# Cryptographic Timestamp Proof — paper_3d-ising-magnetic-mass-gap (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-magnetic-mass-gap (v3)`
- **Proof Package Generated:** `2026-12-23 05:49:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b16716aebf9f915c355b0df068d6a1f31349f4e0b25b3c65a72c5da0f8bcd631`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:49:23 UTC** (signed by DigiCert, serial `0xA90C55D15C4A69D629DAA7C3A894CAAE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_magnetic_mass_gap_v3_frozen.pdf` | 759,590 | `97b6b2c5ebbdcb9b013d5247cb187d6563ae9021342b4da75ace8da1d4a93e20` |
| `3d_ising_magnetic_mass_gap_v3.tex` | 85,074 | `b8def16e6e65a64c339d881eea6b38d21ca814341c068a4c95e51789be982f12` |
| `3d_ising_magnetic_mass_gap_v3_source.zip` | 202,904 | `feedebb4ce871f055d795c87a8bbdf9744cb2aed7c140b3097c23f3c740dd2b7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b16716aebf9f915c355b0df068d6a1f31349f4e0b25b3c65a72c5da0f8bcd631`) at **`2026-12-23 05:49:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_magnetic_mass_gap_v3_frozen.pdf.tsr` certifies `3d_ising_magnetic_mass_gap_v3_frozen.pdf` (SHA-256 `97b6b2c5ebbdcb9b013d5247cb187d6563ae9021342b4da75ace8da1d4a93e20`) at **`2026-12-23 05:49:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b16716aebf9f915c355b0df068d6a1f31349f4e0b25b3c65a72c5da0f8bcd631`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_magnetic_mass_gap_v3_frozen.pdf.ots` certifies `3d_ising_magnetic_mass_gap_v3_frozen.pdf` (SHA-256 `97b6b2c5ebbdcb9b013d5247cb187d6563ae9021342b4da75ace8da1d4a93e20`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25553545
- **GitHub:** https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25553545`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-magnetic-mass-gap (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_magnetic_mass_gap_v3_frozen.pdf` and `3d_ising_magnetic_mass_gap_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
