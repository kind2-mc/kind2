(lang dune 3.18)

(name kind2)

(license Apache-2.0)
(authors "The Kind 2 development team")
(maintainers "Daniel Larraz <daniel-larraz@uiowa.edu>")
(source
  (github kind2-mc/kind2))

(package
 (name kind2)
 (synopsis
   "Multi-engine, parallel, SMT-based automatic model checker for safety properties of Lucent programs")
 (description "Kind 2 is an open-source, multi-engine, SMT-based automatic model checker for safety properties of finite-state
or infinite-state synchronous reactive systems expressed in Lucent, an extension of the Lustre language.
In its basic configuration it takes as input a Lucent file annotated with properties to be proven invariant,
and outputs for each property either a confirmation or a counterexample, i.e., a sequence inputs that falsifies the property.
More advanced features include contract-based compositional verification, proof generation for proven properties, and contract-based test generation.")
 (homepage "https://kind.cs.uiowa.edu")
 (documentation "https://kind.cs.uiowa.edu/docs/main/user/")
 (maintenance_intent "(any)")
 (depends
  (ocaml
   (>= 5.5.1))
  dune
  dune-build-info
  (menhir
   (>= 20181026)) ; moxiParser.mly uses "token aliases", which were added in menhir 20181026
  num
  (odoc
   (and
    :with-doc
    (>= 3.0))) ; developer docs post-processing assumes odoc 3's odoc.support/ layout
  (ounit2 :with-test)
  yojson
 )
)

(package
 (name kmoxi)
 (synopsis "A model checker for the MoXI language based on Kind 2")
 (description "kMoXI is a model checker for the MoXI language that uses Kind 2 back-end technology for model checking")
 (homepage "https://kind.cs.uiowa.edu/")
 (maintenance_intent "(any)")
 (depends
  (ocaml
   (>= 5.5.1))
  dune
  dune-build-info
  (menhir
   (>= 20181026)) ; moxiParser.mly uses "token aliases", which were added in menhir 20181026
  num
  (odoc
   (and
    :with-doc
    (>= 3.0))) ; developer docs post-processing assumes odoc 3's odoc.support/ layout
  (ounit2 :with-test)
  yojson
 )
)

(using menhir 2.0)

(generate_opam_files true)
