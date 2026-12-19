# -*- coding: utf-8 -*-
"""Regression suite for the zero-exception, zero-size-cutoff privacy & hygiene gate (v2)."""
from __future__ import annotations

import hashlib
from pathlib import Path
import unittest

from scripts.check_privacy_and_hygiene import (
    audit_python_ast_obfuscation,
    check,
    parse_git_tree_entries,
    scan_line_privacy,
    scan_text_privacy,
)

ROOT = Path(__file__).resolve().parents[1]


def _rt_join(*parts: str) -> str:
    """Assemble synthetic negative-test vectors at runtime without static literal folding."""
    return "".join(parts)


class TestPrivacyAndHygieneGate(unittest.TestCase):
    def test_repository_worktree_and_git_objects_pass_with_zero_exceptions_and_zero_findings(self) -> None:
        report = check(ROOT)
        self.assertEqual(report["status"], "passed", msg=f"Unexpected privacy findings: {report['findings'][:5]}")
        self.assertEqual(report["findings_count"], 0)
        self.assertEqual(report["scoped_rules"]["non_license_sha256_literals_in_gate_script"], 0)
        self.assertIsNone(report["size_cutoff_bytes"])
        self.assertFalse((ROOT / "corpus").exists())
        self.assertFalse((ROOT / "fixtures").exists())
        self.assertFalse((ROOT / "benchmarks").exists())
        self.assertFalse(report["scoped_rules"]["corpus_non_webmail_emails_permitted"])
        self.assertGreaterEqual(report["files_scanned"], 75)
        self.assertGreater(report["lines_scanned"], 20000)
        self.assertGreaterEqual(report["git_objects_scanned"], 85)

    def test_negative_vectors_caught_via_runtime_splicing(self) -> None:
        # 1. Arbitrary Windows drive paths, MSYS paths, and POSIX local home paths
        win_research = _rt_join("C:", "\\", "research", "\\notes.txt")
        win_slash = _rt_join("E:", "/", "backup/archive.json")
        msys_path = _rt_join("/", "d", "/workspace/secret.py")
        posix_local = _rt_join("/", "Users", "/alice_dev/repo/main.py")
        public_url = "https://www.example.gov/portal/home/index.html"

        self.assertIn("windows-private-path", scan_line_privacy(win_research))
        self.assertIn("windows-private-path", scan_line_privacy(win_slash))
        self.assertIn("msys-private-path", scan_line_privacy(msys_path))
        self.assertIn("posix-private-path", scan_line_privacy(posix_local))
        self.assertNotIn("posix-private-path", scan_line_privacy(public_url))

        # 2. Local URI, API keys (including AIza with zero exceptions), Bearer, identity-only & password URL userinfo
        local_uri = _rt_join("file", "://localhost/etc/hosts")
        fake_sk = _rt_join("sk-proj-", "A1b2C3d4E5f6G7h8I9j0K1l2M3n4")
        fake_aiza = _rt_join("AIza", "SyA1B2C3D4E5F6G7H8I9J0K1L2M3N4O5P6")
        fake_gh = _rt_join("ghp_", "9" * 28)
        fake_sess = _rt_join("local-", "a1b2c3d4" * 4)
        fake_url_id_only = _rt_join("https://", "maintainer_handle", "@", "github.com/org/repo.git")
        fake_url_pw = _rt_join("https://", "admin:Sup3rS3cretPw", "@", "internal.example.org/api")

        self.assertIn("file-uri", scan_line_privacy(local_uri))
        self.assertIn("credential", scan_line_privacy(fake_sk))
        self.assertIn("credential", scan_line_privacy(fake_aiza))
        self.assertIn("credential", scan_line_privacy(fake_gh))
        self.assertIn("local-session-id", scan_line_privacy(fake_sess))
        self.assertIn("url-userinfo", scan_line_privacy(fake_url_id_only))
        self.assertIn("url-userinfo", scan_line_privacy(fake_url_pw))

        # 3. Emails (non-corpus email blocked unless approved placeholder / maintainer GitHub noreply; personal webmail blocked everywhere) & ORCID
        fake_webmail = _rt_join("researcher.name", "@", "gmail.com")
        fake_inst_email = _rt_join("alice", "@", "university.edu")
        fake_other_gh_noreply = _rt_join("other_account", "@", "users.noreply.github.com")
        fake_orcid = _rt_join("0000-0002-", "1825-0097")

        self.assertIn("personal-webmail", scan_line_privacy(fake_webmail, is_public_corpus_text=True))
        self.assertIn("non-corpus-email", scan_line_privacy(fake_inst_email, is_public_corpus_text=False))
        self.assertIn("non-corpus-email", scan_line_privacy(fake_other_gh_noreply, is_public_corpus_text=False))
        self.assertNotIn("non-corpus-email", scan_line_privacy("Contact: noreply@example.invalid", is_public_corpus_text=False))
        self.assertNotIn("non-corpus-email", scan_line_privacy("Author: 22747926+xngg1021@users.noreply.github.com", is_public_corpus_text=False))
        self.assertNotIn("non-corpus-email", scan_line_privacy("Author: xngg1021@users.noreply.github.com", is_public_corpus_text=False))
        self.assertIn("orcid-identifier", scan_line_privacy(fake_orcid))

        # 4. SHA-256 fingerprint matching + multi-line continuation folding + Git tree binary parser
        canary_tok = "synthetic_private_handle_9941"
        canary_fp = frozenset({hashlib.sha256(canary_tok.encode("utf-8")).hexdigest()})
        self.assertIn("private-identifier-fingerprint", scan_line_privacy(f"Author: {canary_tok}", fingerprints=canary_fp))
        folded_text = _rt_join("prefix = sk-proj-\\", "\n", "Z9y8X7w6V5u4T3s2R1q0P9o8N7m6")
        folded_hits = scan_text_privacy(folded_text)
        self.assertTrue(any("credential-folded" in h["categories"] for h in folded_hits))

        nul = bytes([0])
        oid_a = bytes([17]) * 20
        oid_b = bytes([34]) * 20
        raw_tree = b"100644 README.md" + nul + oid_a + b"100644 dump.sqlite" + nul + oid_b
        self.assertEqual(parse_git_tree_entries(raw_tree), ["README.md", "dump.sqlite"])

        # 5. Python AST obfuscation (`chr` join + `fromhex`)
        obf_py = _rt_join(
            "secret_path = ''.join([chr(67), chr(58), chr(47), chr(85), chr(115), chr(101), chr(114), chr(115), chr(47), chr(97)])",
            "\n",
            "raw_tok = bytes.",
            "fromhex('deadbeef')\n",
        )
        ast_hits = audit_python_ast_obfuscation(obf_py)
        all_cats = {c for h in ast_hits for c in h["categories"]}
        self.assertIn("obfuscated-windows-private-path", all_cats)
        self.assertIn("obfuscated-fromhex-literal", all_cats)


if __name__ == "__main__":
    unittest.main()
