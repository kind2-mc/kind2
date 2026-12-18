;; The stubs of kind2_stubs.c, for Kind 2 in WebAssembly (see wasm/)

(module
   ;; Windows only: see kind2_stubs.c
   (func (export "kind2_arm_native_timeout")
      (param (ref eq)) (param (ref eq)) (result (ref eq))
      (ref.i31 (i32.const 0))))
