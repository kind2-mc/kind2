let package_name = "kind2"

(* The version of kmoxi, which is its own: it changes with kmoxi, whatever
   the version of Kind 2, and is set by hand *)
let kmoxi_version = "v0.1.0"

let base_version = "v4.0.0"

(* The version of Kind 2 is that of the kind2 package when dune-project sets
   one (in a release), for kind2 and kmoxi alike; Build_info would give kmoxi
   the version of package kmoxi instead *)
let version =
  if Kind2PackageVersion.version <> "" then
    "v" ^ Kind2PackageVersion.version
  else
  (match Build_info.V1.version () with
   | None -> (* No git *) base_version
   | Some v ->
     let str = Build_info.V1.Version.to_string v in
     let str_len = String.length str in
     if (str_len >= 3 && str.[2]='.') then
      (* Tag with v prefix *)
      str
     else if (str_len >= 2 && str.[1]='.') then
      (* Dune-project version without v prefix; add v prefix *)
      "v" ^ str
     else (* Git without tags *)
      base_version ^ "-g" ^ str
  )
