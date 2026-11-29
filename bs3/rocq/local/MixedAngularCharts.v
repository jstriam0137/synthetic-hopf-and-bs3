From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MixedMeridianComparison.
Local Open Scope path_scope.
Module MixedAngularCharts.
Local Notation turn:=equiv_trijoin_twist.
Local Notation meridian:=MixedPolarMeridian.MixedPolarMeridian.path.
Local Notation original:=TrijoinPolarMeridian.TrijoinPolarMeridian.axial.
Local Notation comparison:=AxialMeridianComparison.AxialMeridianComparison.axial.
Local Notation image:=MeridianReindexing.MeridianReindexing.image.

Section Chart.
Context {S Q N U Y:Type}(read:Q->Join N U)(change:Join N (Join S U)->Y).
Let reorder:=(turn N S U)^-1.
Definition chart:=change o reorder o functor_join (idmap:S->S) read.
Definition radial (s:S)(z:Q):
 ap chart (jglue s z)^ = ap change (original s (read z)).
Proof.
 pose (p:=jglue s z).
 refine (ap_compose (reorder o functor_join (idmap:S->S) read) change p^ @ _).
 apply ap. refine (ap_compose (functor_join (idmap:S->S) read) reorder p^ @ _).
 exact (ap (ap reorder) (ap_V _ p @ ap inverse (functor_join_beta_jglue (idmap:S->S) read s z))).
Defined.
End Chart.

Section Axis.
Context `{Univalence}{N A U D Q:Type}(e:U<~>D)(read:Q->Join N U).
Local Notation inner:=(equiv_functor_join (equiv_idmap:A<~>A) e).
Local Notation change:=(functor_join (idmap:N->N) inner).
Local Notation include:=(functor_join (idmap:N->N) (fun u=>@joinr A D (e u))).
Let base:=@image H N U (Join A U) (@joinr A U) (Join A D) inner.
Definition axial_rim:=base.1.
Definition axial_nodes:=fst base.2.
Definition axial (s:A)(z:Q):
 axial_rim (read z) @ ap (chart read change) (jglue s z)^ =
 meridian (fun u=>@joinr A D (e u)) (joinl s) (fun u=>(jglue s (e u))^) (read z).
Proof.
 refine (whiskerL _ (radial read change s z @ ap (ap change) (comparison s (read z))) @
     snd base.2 (joinl s) (fun u=>(jglue s u)^) (read z) @ _).
 refine (ap (fun m=>meridian (fun u=>@joinr A D (e u)) (joinl s) m (read z)) (path_forall _ _ _)).
 intro u. exact (ap_V inner _ @ ap inverse (functor_join_beta_jglue (idmap:A->A) e s u)).
Defined.
End Axis.
Section Diagonal.
Context `{Univalence}{N A D Q:Type}(read:Q->Join N A).
Local Notation change:=(functor_join (idmap:N->N) (join_sym D A)).
Definition diagonal (s:D)(z:Q):
 MixedMeridianComparison.MixedMeridianComparison.diagonal_rim (read z) @
 ap (chart read change) (jglue s z)^ = MixedPolarMeridian.MixedPolarMeridian.diagonal s (read z) :=
 whiskerL _ (radial read change s z) @ MixedMeridianComparison.MixedMeridianComparison.diagonal s (read z).
End Diagonal.
End MixedAngularCharts.
