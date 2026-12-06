#!/bin/bash
# Generate the files needed to publish a release of rocq-libhyps in the
# Rocq opam repository (https://github.com/rocq-prover/opam).
#
# Usage: resources/release_opam.sh VERSION [OUTDIR]
#
#   VERSION  an existing git tag, e.g. 5.1.0
#   OUTDIR   output directory (default: _release, ignored by git)
#
# Produces, from the state of the repository *at the tag*:
#
#   OUTDIR/LibHyps-VERSION.tar.gz       the source archive, to upload as
#                                       an asset of the GitHub release
#   OUTDIR/rocq-libhyps.VERSION/opam    the opam file to submit, i.e.
#                                       rocq-libhyps.opam + "date:" tag
#                                       + url {} section with checksum
#
# Nothing is pushed or uploaded: the commands to do so are printed at
# the end. See docs/releasing.md.

set -euo pipefail

PKG=rocq-libhyps
REPO=https://github.com/Matafou/LibHyps

die() { echo "error: $*" >&2; exit 1; }

[ $# -ge 1 ] && [ $# -le 2 ] || die "usage: $0 VERSION [OUTDIR]"
VERSION=$1

cd "$(git rev-parse --show-toplevel)"
OUT=${2:-_release}

git rev-parse -q --verify "refs/tags/$VERSION" >/dev/null \
    || die "no git tag named '$VERSION' (create it first: git tag $VERSION)"

OPAMSRC=$(git show "$VERSION:$PKG.opam" 2>/dev/null) \
    || die "$PKG.opam does not exist at tag $VERSION"

OPAMNOCOMMENT=$(grep -v '^[[:space:]]*#' <<<"$OPAMSRC")
if grep -q '^url' <<<"$OPAMNOCOMMENT" || grep -q '"date:' <<<"$OPAMNOCOMMENT"; then
    die "$PKG.opam at tag $VERSION already has a url {} section or a date: tag; remove them"
fi

NAME=LibHyps-$VERSION
ARCHIVE=$OUT/$NAME.tar.gz
OPAMDIR=$OUT/$PKG.$VERSION
mkdir -p "$OPAMDIR"
OUT=$(cd "$OUT" && pwd)
ARCHIVE=$OUT/$NAME.tar.gz
OPAMDIR=$OUT/$PKG.$VERSION

# Source archive. It is uploaded as a release asset because GitHub does
# not guarantee the checksum stability of its auto-generated archives.
git archive --format=tar.gz --prefix="$NAME/" -o "$ARCHIVE" "$VERSION"

if command -v sha512sum >/dev/null; then
    SUM=$(sha512sum "$ARCHIVE" | cut -d' ' -f1)
else
    SUM=$(shasum -a 512 "$ARCHIVE" | cut -d' ' -f1)
fi

# Release date = date of the tagged commit.
DATE=$(git log -1 --format=%cs "$VERSION")

URL=$REPO/releases/download/$VERSION/$NAME.tar.gz

# Drop the leading comment block, add the date in tags: [...], append url.
{
    awk -v date="$DATE" '
        !started && (/^#/ || /^[[:space:]]*$/) { next }
        { started = 1 }
        /^tags:[[:space:]]*\[/ { intags = 1 }
        intags && /^\]/ { print "  \"date:" date "\""; intags = 0 }
        { print }
    ' <<<"$OPAMSRC"
    echo
    echo "url {"
    echo "  src: \"$URL\""
    echo "  checksum: \"sha512=$SUM\""
    echo "}"
} > "$OPAMDIR/opam"

grep -q "\"date:$DATE\"" "$OPAMDIR/opam" \
    || die "could not insert the date: no 'tags: [' section in $PKG.opam?"

if command -v opam >/dev/null; then
    echo "== opam lint"
    opam lint "$OPAMDIR/opam" || die "opam lint failed on $OPAMDIR/opam"
fi

cat <<EOF

Generated:
  $ARCHIVE
  $OPAMDIR/opam

Next steps (see docs/releasing.md):

  1. Create the GitHub release and upload the archive:
       gh release create $VERSION --title "LibHyps $VERSION" --notes-file CHANGES.md
       gh release upload $VERSION $ARCHIVE
     then check that the url is reachable:
       curl -fsIL $URL >/dev/null && echo OK

  2. In your clone of rocq-prover/opam ("upstream" = the remote of the
     official repository, see "git remote -v"):
       git fetch upstream
       git checkout -B $PKG.$VERSION upstream/master
       mkdir -p released/packages/$PKG/$PKG.$VERSION
       cp $OPAMDIR/opam released/packages/$PKG/$PKG.$VERSION/opam
       opam lint --check-upstream released/packages/$PKG/$PKG.$VERSION/opam
       git add released/packages/$PKG/$PKG.$VERSION/opam
       git commit -m "Package $PKG.$VERSION"
       git push origin $PKG.$VERSION
     and open a pull request against rocq-prover/opam.
EOF
