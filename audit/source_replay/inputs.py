"""Fetch and verify the input files used by the source build."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory


EXTRA_INPUTS = 'oppermann-extra-inputs.tar'


def digest(path):
    value = sha256()
    with path.open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b''):
            value.update(chunk)
    return value.hexdigest()


def checksums(path):
    return {name: checksum for checksum, name in
            (line.split(maxsplit=1) for line in path.read_text().splitlines())}


def extra_inputs(root):
    files = checksums(root / 'SHA256SUMS')
    certs = {name: sha for name, sha in files.items()
             if name.startswith('oppermann-p2/initial-data/') and name.endswith('.cert')
             and name != 'oppermann-p2/initial-data/global.cert'}
    global_cert = 'legendre-p2/lean/initial-data/global.cert'
    certs[global_cert] = files[global_cert]
    if len(certs) != 45:
        raise ValueError('The initial proof requires 45 prime-window certificate files')
    for name in ('model-212.bin', 'rectangles-2096-2100.bin'):
        path = f'legendre-p2/lean/dyadic-data/{name}'
        certs[path] = files[path]
    wheel = 'oppermann-p2/data/research-2026-12-05/finite-shared-sieve'
    for name in (
        'wheel-30030-corners.tsv', 'wheel-30030-suffix.bin',
        'wheel-30030-absolute.bin', 'wheel-30030-raw-seed.bin',
        'hard-30030-bank-1664.bin', 'wheel-30030-split-suffix.bin',
        'wheel-30030-split-seed.bin', 'hard-30030-split-1664.bin',
    ):
        path = f'{wheel}/{name}'
        certs[path] = files[path]
    return certs


def first_invalid(root, files):
    for name in files:
        if not (root / name).is_file():
            return name
    return next((name for name, expected in files.items() if digest(root / name) != expected), None)


def pack_extra_inputs(root, source, output):
    files = extra_inputs(root)
    invalid = first_invalid(source, files)
    if invalid:
        raise ValueError(f'Missing or modified certificate: {source / invalid}')
    with TemporaryDirectory(prefix='.replay-inputs-', dir=output.parent) as directory:
        pending = Path(directory) / output.name
        with tarfile.open(pending, 'w', dereference=True) as bundle:
            for name in sorted(files):
                bundle.add(source / name, arcname=name, recursive=False)
        pending.replace(output)


def unpack_extra_inputs(bundle, root, files):
    # Every member must be one of the pinned certificate paths and match its digest.
    with TemporaryDirectory(prefix='.replay-inputs-', dir=root) as directory:
        pending = Path(directory)
        with tarfile.open(bundle, 'r:') as archive:
            seen = set()
            for member in archive:
                name = member.name
                if name not in files or name in seen or not member.isfile():
                    raise ValueError(f'Unexpected proof input archive member: {name}')
                seen.add(name)
                path = pending / name
                path.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as source, path.open('xb') as output:
                    shutil.copyfileobj(source, output)
        invalid = first_invalid(pending, files)
        if invalid:
            raise ValueError(f'Missing or modified proof input archive member: {invalid}')
        for name in files:
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            (pending / name).replace(dest)


def fetch(name, release_url, cache, assets_dir):
    if assets_dir is not None:
        asset = assets_dir / name
        if not asset.is_file():
            raise FileNotFoundError(f'Missing proof replay asset: {asset}')
        return asset
    asset = cache / name
    if not asset.is_file():
        pending = asset.with_suffix(asset.suffix + '.partial')
        print(f'Downloading {name}', flush=True)
        subprocess.run(['curl', '--fail', '--location', '--retry', '3', '--output', str(pending),
                        f'{release_url}/{name}'], check=True)
        pending.replace(asset)
    return asset


def extract_zstd(bundle, dest):
    with subprocess.Popen(['zstd', '-dc', str(bundle.resolve())], stdout=subprocess.PIPE) as decoder:
        unpack = subprocess.run(['tar', '-xf', '-', '-C', str(dest)], stdin=decoder.stdout)
        decoder.stdout.close()
        if decoder.wait() or unpack.returncode:
            raise RuntimeError(f'Could not extract {bundle}')


def prepare_inputs(root, release_url, cache, assets_dir):
    proof = root / 'oppermann-p2'
    spaced = checksums(proof / 'spaced-assets.sha256')
    groups = [
        ('oppermann-shared-inputs.tar.zst', root,
         checksums(root / 'audit/source_replay/shared-inputs.sha256')),
        ('oppermann-spaced-source.tar.zst', proof,
         {name: sha for name, sha in spaced.items() if name.startswith('generated/spaced/')}),
        ('oppermann-spaced-runtime.tar.zst', proof,
         {name: sha for name, sha in spaced.items() if name.startswith('generated/spaced-inputs/')}),
    ]
    if sum(len(files) for _, _, files in groups[1:]) != len(spaced):
        raise ValueError('Unclassified file in spaced-assets.sha256')
    archive_hashes = checksums(root / 'oppermann-shared-inputs.tar.zst.sha256')
    archive_hashes.update(checksums(proof / 'spaced-archives.sha256'))
    for name, dest, files in groups:
        if first_invalid(dest, files) is None:
            continue
        bundle = fetch(name, release_url, cache, assets_dir)
        if digest(bundle) != archive_hashes[name]:
            if assets_dir is None:
                bundle.unlink()
            raise ValueError(f'SHA-256 mismatch for {bundle}')
        print(f'Extracting {name}', flush=True)
        extract_zstd(bundle, dest)
        invalid = first_invalid(dest, files)
        if invalid:
            raise ValueError(f'Missing or modified proof input after extraction: {dest / invalid}')
    files = extra_inputs(root)
    if first_invalid(root, files) is not None:
        bundle = fetch(EXTRA_INPUTS, release_url, cache, assets_dir)
        try:
            unpack_extra_inputs(bundle, root, files)
        except (ValueError, tarfile.TarError):
            if assets_dir is None:
                bundle.unlink()
            raise


def prepare_current_inputs(root, release_url, cache, assets_dir):
    manifest = root / 'audit/source_replay/current-inputs.json'
    archives = json.loads(manifest.read_text())['archives']
    dest = root / 'oppermann-p2/generated/current'
    for name, info in archives.items():
        members = info['members']
        if first_invalid(dest, members) is None:
            continue
        bundle = fetch(name, release_url, cache, assets_dir)
        if digest(bundle) != info['sha256']:
            if assets_dir is None:
                bundle.unlink()
            raise ValueError(f'SHA-256 mismatch for {bundle}')
        print(f'Extracting {name}', flush=True)
        with TemporaryDirectory(prefix='.current-replay-', dir=dest) as directory:
            pending = Path(directory)
            extract_zstd(bundle, pending)
            if {path.name for path in pending.iterdir()} != set(members):
                raise ValueError(f'Unexpected members in {bundle}')
            if any(path.is_symlink() or not path.is_file() for path in pending.iterdir()):
                raise ValueError(f'Expected regular files in {bundle}')
            invalid = first_invalid(pending, members)
            if invalid:
                raise ValueError(f'Missing or modified proof input {invalid} in {bundle}')
            for member in members:
                (pending / member).replace(dest / member)
