# For debugging purposes, it is desirable to patch the Rocq extracted code
# This is done by calling `make prover` once the Rocq code is extracted

.PHONY: clean cleanaux coq test cleantest benchmark paper

.NOTPARALLEL:

-include RocqMakefile.conf

ifneq (,$(COQBIN))
# add an ending /
COQBIN:=$(COQBIN)/
endif

VFILES := Lit.v Clause.v CnfSolver.v Formula.v Syntax.v KeyInt.v  Lib.v PatriciaR.v  Prover.v  ReifClasses.v  Tac.v 
VFILESTHY := $(addprefix theories/,$(VFILES))
ALLVFILES := Itauto.v  NOlia.v Itauto.v Ctauto.v Lia.v $(VFILES)
ALLVFILESTHY := $(addprefix theories/,$(ALLVFILES))

all : RocqMakefile RocqMakefile_ml src/patch/mlpatch.exe $(ALLVFILESTHY) 
	$(MAKE) -f RocqMakefile_ml  COQBIN=$(COQBIN) 


src/prover.ml :  RocqMakefile $(VFILESTHY)
	$(MAKE) -f RocqMakefile theories/CnfSolver.vo COQBIN=$(COQBIN) 
	$(MAKE) -f RocqMakefile theories/Prover.vo COQBIN=$(COQBIN) 

src/patch/mlpatch.exe :
	$(MAKE) -C src/patch

HASOCAMLFORMAT := $(shell command -v ocamlformat 2> /dev/null)

src/proverPatch.in : src/prover.ml src/ppprover.ml src/patch/mlpatch.exe
	./src/patch/mlpatch.exe -ifile src/prover.ml -pfile src/ppprover.ml > src/proverPatch.in

src/proverPatch.ml : src/proverPatch.in
ifdef $(HASOCAMLFORMAT)
	ocamlformat src/proverPatch.in > src/proverPatch.ml
else
	cp src/proverPatch.in src/proverPatch.ml
endif

# merlin complains about a missing -rectype...
.merlin : RocqMakefile_ml
	$(MAKE) -f RocqMakefile_ml .merlin

src/cdcl_plugin.cmxs  : RocqMakefile_ml src/cdcl.ml
	$(MAKE) -f RocqMakefile_ml src/cdcl_plugin.cmxs COQBIN=$(COQBIN) 

RocqMakefile_ml RocqMakefile_ml.conf : src/proverPatch.ml
	$(COQMKFILE) -f _RocqProject_ml -o RocqMakefile_ml

RocqMakefile RocqMakefile.conf : _RocqProject
	rocq makefile -f _RocqProject -o RocqMakefile



UINT := $(shell rocq -config | grep COQCORELIB | cut -f2 -d'=')/kernel

src/prover.cmx : src/prover.ml
	ocamlc -annot -I $(UINT) -rectypes -c src/prover.mli
	ocamlc -annot -I $(UINT) -I src -rectypes -c src/prover.ml

install :
	$(MAKE) -f RocqMakefile install
	$(MAKE) -f RocqMakefile_ml install

uninstall:
	$(MAKE) -f RocqMakefile uninstall

cleanaux : 
	rm -f src/prover.*  src/proverPatch.ml src/patch/mlpatch

clean : cleanaux 
	$(MAKE) -f RocqMakefile clean
	$(MAKE) -f RocqMakefile_ml clean
	$(MAKE) -C src/patch clean
	rm -f RocqMakefile.conf RocqMakefile RocqMakefile_ml RocqMakefile_ml.conf




TESTSUITE = arith.v  refl_bool.v no_test_lia.v no_test_lra.v btauto.v comp.v modulo.v impl.v
ISSUES    =  cnf.v issue_2.v issue_3.v issue_5.v issue_6.v issue_8.v issue_9.v issue_10.v \
	issue_11.v issue_12.v issue_13.v issue_14.v issue_15.v issue_16.v issue_19.v issue_20.v issue_21.v \
	issue_22.v issue_23.v issue_cc.v issue_25.v issue_28.v

ALLTESTV = $(addprefix test-suite/,$(TESTSUITE)) $(addprefix issues/,$(ISSUES))
ALLTESTVO = $(ALLTESTV:.v=.vo)

BENCH = pigeon_hole.v
ALLBENCHV = $(addprefix benchmark/,$(BENCH))
ALLBENCHVO = $(ALLBENCHV:.v=.vo)

COQC ?= $(COQBIN)rocq compile

%.vo : %.v
	OCAMLPATH=$(CURDIR)/src:$(CURDIR):$$OCAMLPATH $(COQC) $(COQMF_COQLIBS_NOML) $<

test : $(ALLTESTVO)

benchmark : $(ALLBENCHVO)

cleantest :
	rm -f $(ALLTESTVO)


