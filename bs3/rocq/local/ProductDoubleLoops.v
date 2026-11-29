From HoTT Require Import Basics Types.
Local Open Scope path_scope.
(** Two independent second loops specify one second loop in a product.
    Using the inverse of the path-space equivalence keeps both projections
    definitionally equal to ordinary action on paths. *)
Section Products.
Context {A B:Type}(a:A)(b:B).
Local Notation x:=((a,b):(A*B)%type).
Let read: (x=x)<~>((a=a)*(b=b))%type:=(equiv_path_prod x x)^-1%equiv.
Let second:=equiv_ap read (idpath x) (idpath x).
Definition pair_double (u:idpath a=idpath a)(v:idpath b=idpath b):idpath x=idpath x:=
 second^-1 (path_prod' u v).
Definition pair_double_fst (u:idpath a=idpath a)(v:idpath b=idpath b):
 ap (@ap _ _ fst x x) (pair_double u v)=u.
Proof.
 refine (ap_compose read fst (pair_double u v) @ _).
 exact (ap (ap fst) (eisretr second (path_prod' u v)) @ ap_fst_path_prod' u v).
Defined.
Definition pair_double_snd (u:idpath a=idpath a)(v:idpath b=idpath b):
 ap (@ap _ _ snd x x) (pair_double u v)=v.
Proof.
 refine (ap_compose read snd (pair_double u v) @ _).
 exact (ap (ap snd) (eisretr second (path_prod' u v)) @ ap_snd_path_prod' u v).
Defined.
Definition pair_double_eta (t:idpath x=idpath x):pair_double
  (ap (@ap _ _ fst x x) t) (ap (@ap _ _ snd x x) t)=t.
Proof.
 apply (equiv_inj second). refine (eisretr second _ @ _).
 refine (ap011 (path_prod _ _) (ap_compose read fst t) (ap_compose read snd t) @ _).
 exact (eta_path_prod (second t)).
Defined.
End Products.
