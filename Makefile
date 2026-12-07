
.PHONY: tests LibHyps test-installed test-installed-docker notations check-notations

lib: sanity
	make -C LibHyps

# Use this instead of make lib when the debug code is present
make debug:
	make -C LibHyps
	make -C tests

tests: lib
	make -C tests

all: lib tests

tests-nolib:
	make -C tests

clean:
	make -C LibHyps clean
	make -C tests clean

# Don't install test files
install: lib
	make -C LibHyps install

# Check the *installed* library (run after "make install" or "opam
# install"): the Require commands users write must work.
test-installed:
	./tests/installed/test_installed.sh

# Same check, without installing anything on this machine: in a
# throw-away Docker container (same images as the CI), install the
# package with opam from the working tree (uncommitted changes
# included, build artifacts excluded), then run test-installed.
#   make test-installed-docker
#   make test-installed-docker ROCQ_VERSIONS="9.0 9.1 9.2 dev"
ROCQ_VERSIONS ?= 9.2
ROCQ_IMAGE ?= rocq/rocq-prover

test-installed-docker:
	@for v in $(ROCQ_VERSIONS); do \
	  echo "===== $(ROCQ_IMAGE):$$v"; \
	  git ls-files -z -co --exclude-standard \
	  | tar --null -T - -cf - \
	  | docker run -i --rm $(ROCQ_IMAGE):$$v bash -c '\
	      set -e; mkdir /tmp/LibHyps; cd /tmp/LibHyps; tar xf -; \
	      opam pin add -y -k path rocq-libhyps . ; \
	      ./tests/installed/test_installed.sh' \
	  || { echo "===== FAILED with $(ROCQ_IMAGE):$$v"; exit 1; }; \
	done

# Regenerate the Ltac1 notations of especialize / assert premise
# (between the markers in LibHyps/Especialize.v).
notations:
	./resources/gen_especialize_notations.py LibHyps/Especialize.v

# Fail if they are not up to date (used by the CI).
check-notations:
	./resources/gen_especialize_notations.py --check LibHyps/Especialize.v

sanity:
	@./testDebug.sh
