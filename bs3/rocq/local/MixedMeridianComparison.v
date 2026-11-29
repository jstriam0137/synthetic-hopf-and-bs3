From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require AxialMeridianComparison MeridianReindexing.
Local Open Scope path_scope.
Module MixedMeridianComparison.
Local Notation actual:=TrijoinPolarMeridian.TrijoinPolarMeridian.axial.
Local Notation meridian:=MixedPolarMeridian.MixedPolarMeridian.path.
Local Notation axial:=AxialMeridianComparison.AxialMeridianComparison.axial.
Local Notation image:=MeridianReindexing.MeridianReindexing.image.
Local Notation source:=MeridianReindexing.MeridianReindexing.source.
Section Diagonal.
Context `{Univalence}{N A D:Type}.
Local Notation swap:=(functor_join (idmap:N->N) (join_sym D A)).
Let coord:=@image H N A (Join D A) (@joinr D A) (Join A D) (equiv_join_sym D A).
Definition diagonal_rim:=coord.1.
Definition diagonal_nodes:=fst coord.2.
Definition diagonal (d:D)(z:Join N A):
 diagonal_rim z @ ap swap (actual d z)=MixedPolarMeridian.MixedPolarMeridian.diagonal d z.
Proof.
 refine (whiskerL _ (ap (ap swap) (axial d z)) @ snd coord.2 (joinl d) (fun a=>(jglue d a)^) z @ _).
 refine (ap (fun m=>meridian (@joinl A D) (joinr d) m z) (path_forall _ _ _)).
 intro a. exact (ap_V (join_sym D A) _ @ ap inverse (join_sym_beta_jglue d a) @ inv_V _).
Defined.
End Diagonal.
Section Axial.
Context `{Univalence}{N A U D:Type}(e:U<~>D).
Local Notation inner:=(equiv_functor_join (equiv_idmap:A<~>A) e).
Local Notation outer:=(functor_join (idmap:N->N) inner).
Let left:=@source H N U D (Join A D) (@joinr A D) e.
Let right:=@image H N U (Join A U) (@joinr A U) (Join A D) inner.
Definition axial_rim (z:Join N U):=left.1 z @ right.1 z.
Definition axial_normal (n:N):axial_rim (joinl n)=1:=
 (fst (fst left.2) n @@ fst (fst right.2) n).
Definition axial_transverse (u:U):axial_rim (joinr u)=1:=
 (snd (fst left.2) u @@ snd (fst right.2) u).
Definition reindexed (a:A)(z:Join N U):
 axial_rim z @ ap outer (actual a z)=MixedPolarMeridian.MixedPolarMeridian.axial a (functor_join idmap e z).
Proof.
 refine (concat_pp_p _ _ _ @ whiskerL (left.1 z) (whiskerL _ (ap (ap outer) (axial a z)) @
   snd right.2 (joinl a) (fun u=>(jglue a u)^) z @ _) @ snd left.2 (joinl a) (fun d=>(jglue a d)^) z).
 refine (ap (fun m=>meridian (fun u=>@joinr A D (e u)) (joinl a) m z) (path_forall _ _ _)).
 intro u. exact (ap_V inner _ @ ap inverse (functor_join_beta_jglue (idmap:A->A) e a u)).
Defined.
End Axial.
End MixedMeridianComparison.
