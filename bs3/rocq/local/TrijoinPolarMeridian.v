From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module TrijoinPolarMeridian.
Section Axial.
Context {N A D:Type}.
Local Notation turn := (equiv_trijoin_twist N A D).
Definition axial (a:A)(z:Join N D):
 functor_join idmap (@joinr A D) z = @joinr N (Join A D) (joinl a) :=
 ap turn^-1 (jglue a z)^.
Definition axial_normal (a:A)(n:N):
 axial a (joinl n)=jglue n (joinl a).
Proof.
 refine (ap_V turn^-1 _ @ ap inverse (trijoin_rec_beta_join12 (trijoin_twist_recdata A N D) a n) @ _).
 apply inv_V.
Defined.
Definition axial_transverse (a:A)(d:D):
 axial a (joinr d)=ap (@joinr N (Join A D)) (jglue a d)^.
Proof.
 refine (ap_V turn^-1 _ @ ap inverse (trijoin_rec_beta_join13 (trijoin_twist_recdata A N D) a d) @ _).
 exact (ap_V (@joinr N (Join A D)) _)^.
Defined.
End Axial.
Section Diagonal.
Context {N A D:Type}.
Local Notation swap := (functor_join (idmap:N->N) (join_sym D A)).
Definition rim (z:Join N A):functor_join idmap (@joinl A D) z=
 swap (functor_join idmap (@joinr D A) z) :=
 functor_join_compose (idmap:N->N) (@joinr D A) idmap (join_sym D A) z.
Definition diagonal (d:D)(z:Join N A):
 functor_join idmap (@joinl A D) z = @joinr N (Join A D) (joinr d) :=
 rim z @ ap swap (axial d z).
Definition diagonal_normal (d:D)(n:N):
 diagonal d (joinl n)=jglue n (joinr d).
Proof.
 refine (concat_1p _ @ ap (ap swap) (axial_normal d n) @ _).
 exact (functor_join_beta_jglue (idmap:N->N) (join_sym D A) n (joinl d)).
Defined.
Definition diagonal_transverse (d:D)(a:A):
 diagonal d (joinr a)=ap (@joinr N (Join A D)) (jglue a d).
Proof.
 refine (concat_1p _ @ ap (ap swap) (axial_transverse d a) @ _).
 refine ((ap_compose (@joinr N (Join D A)) swap _)^ @ ap_compose (join_sym D A) (@joinr N (Join A D)) _ @ _).
 apply ap. exact (ap_V (join_sym D A) _ @ ap inverse (join_sym_beta_jglue d a) @ inv_V _).
Defined.
End Diagonal.
End TrijoinPolarMeridian.
