"""Read Git's effective email policy before a commit. Never print identities or edit Git."""
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_privacy_and_hygiene import ALLOWED_PLACEHOLDER_EMAILS, ROOT


def allowed(role):
    try:
        reply = subprocess.run(['git', 'var', f'GIT_{role}_IDENT'], cwd=ROOT, capture_output=True,
                               timeout=5, check=True)
        match = re.fullmatch(rb'[^<>\r\n]+<([^<>]+)> [0-9]+ [+-][0-9]{4}', reply.stdout.strip())
        return bool(match and match[1].decode('ascii').casefold() in ALLOWED_PLACEHOLDER_EMAILS)
    except (OSError, UnicodeError, subprocess.SubprocessError):
        return False


if __name__ == '__main__':
    rejected = [role for role in ('AUTHOR', 'COMMITTER') if not allowed(role)]
    if rejected:
        sys.exit('Missing or disallowed Git email: ' + ', '.join(rejected))
    print('Git email preflight passed; run the full privacy gate separately.')
