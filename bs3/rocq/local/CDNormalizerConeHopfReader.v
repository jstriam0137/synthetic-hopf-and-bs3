Require CDEulerCoordinates CDNormalizerConeReader.
(** Compute the actual Hopf reader on both signed Unit-cones.  The
    normalized panel equality retains the given north and south caps. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerConeImage CDEulerHopfInput CDJoinedCorrection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeHopfReader.
Import CDNormalizerConeImage.CDNormalizerConeImage.
Local Notation A:=(Sphere@{Set} 0).
Local Notation C:=(Sphere@{Set} 1).
Local Notation J:=Join@{Set Set Set}.
Local Notation T:=(Susp@{Set} Unit).
Local Notation Q:=(J Bool Unit).
Local Notation Y:=(J Bool Q).
Local Notation beta:=CDJoinedCorrection.CDJoinedCorrection.normalized_beta.
Definition arc (i:T):@joinl Bool Q true=joinl false:=zigzag true false (susp_to_join Unit i).
Definition disk:=CDNormalizerConeReader.CDNormalizerConeReader.panels arc.
Local Instance inner:Contr Q:=contr_equiv (J Unit Bool) (equiv_join_sym Unit Bool).
Local Instance cone:Contr Y:=contr_equiv (J Q Bool) (equiv_join_sym Q Bool).
Local Definition mer (b:Bool):ap CDEulerCoordinates.CDEulerCoordinates.read (zigzag true false b)=merid (Bool_to_S0 b).
Proof. unfold zigzag. rewrite ap_pp,ap_V,!CDEulerCoordinates.CDEulerCoordinates.read_edge. apply concat_p1. Defined.
Section Signed.
Context (k:A).
Let tag (_:Unit):=S0_to_Bool k.
Definition index:Q->J Bool Bool:=functor_join idmap tag.
Definition embed:Y->J Bool (J Bool Bool):=functor_join idmap index.
Definition value (i:T):=index (susp_to_join Unit i).
Definition index_longitude (i:T):CDEulerCoordinates.CDEulerCoordinates.read (value i)=chamber_inclusion k i.
Proof.
  revert i. snapply Susp_ind_FlFr;try reflexivity. intros [].
  apply equiv_p1_1q.
  refine (ap_compose (susp_to_join Unit) (CDEulerCoordinates.CDEulerCoordinates.read o index) (merid tt) @ _).
  refine (ap (ap (CDEulerCoordinates.CDEulerCoordinates.read o index)) (@Susp_rec_beta_merid Unit Q (joinl true) (joinl false)
    (zigzag true false) tt) @ ap_compose index CDEulerCoordinates.CDEulerCoordinates.read (zigzag true false tt) @ _).
  refine (ap (ap CDEulerCoordinates.CDEulerCoordinates.read) (beta idmap tag true false tt) @ mer (tag tt) @ _).
  exact (ap merid (eissect equiv_S0_Bool k) @ (functor_susp_beta_merid (fun _:Unit=>k) tt)^).
Defined.
Definition raw_mark (i:T):ap embed (arc i)=CDEulerHopfInput.CDEulerHopfInput.arc (value i):=
  beta idmap index true false (susp_to_join Unit i).
Definition chart (i:T):ap (CDEulerHopfInput.CDEulerHopfInput.read o embed) (arc i)=merid (chamber_inclusion k i):=
  ap_compose embed CDEulerHopfInput.CDEulerHopfInput.read (arc i) @ ap (ap CDEulerHopfInput.CDEulerHopfInput.read) (raw_mark i) @ CDEulerHopfInput.CDEulerHopfInput.arc_read (value i) @
    ap merid (index_longitude i).
Definition signed_disk `{Univalence}(z:disk):
  normalize k (CDNormalizerConeReader.CDNormalizerConeReader.map_panel (CDEulerHopfInput.CDEulerHopfInput.read o embed) arc (fun i=>merid(chamber_inclusion k i)) chart z)=
    CDCanonicalPanel.CDCanonicalPanel.send_panel k (center CDCanonicalPanel.CDCanonicalPanel.disk).
Proof.
  exact (disk_image arc k ((CDEulerHopfInput.CDEulerHopfInput.read o embed;(1,1));chart) z).
Defined.
Definition signed_restriction `{Univalence} (z:disk)
  (b:forall i,ap CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc (value i))=merid (chamber_inclusion k i)):
  normalize k (CDNormalizerConeReader.CDNormalizerConeReader.map_panel CDEulerHopfInput.CDEulerHopfInput.read (fun i=>CDEulerHopfInput.CDEulerHopfInput.arc(value i)) (fun i=>merid(chamber_inclusion k i)) b
    (CDNormalizerConeReader.CDNormalizerConeReader.map_panel embed arc (fun i=>CDEulerHopfInput.CDEulerHopfInput.arc(value i)) raw_mark z))=
    CDCanonicalPanel.CDCanonicalPanel.send_panel k (center CDCanonicalPanel.CDCanonicalPanel.disk).
Proof.
  pose (v:=CDNormalizerConeReader.CDNormalizerConeReader.compose embed CDEulerHopfInput.CDEulerHopfInput.read arc (fun i=>CDEulerHopfInput.CDEulerHopfInput.arc(value i)) (fun i=>merid(chamber_inclusion k i))
    raw_mark b z).
  refine (ap (normalize k) v @ _).
  exact (disk_image arc k ((CDEulerHopfInput.CDEulerHopfInput.read o embed;(1,1));
    fun i=>ap_compose embed CDEulerHopfInput.CDEulerHopfInput.read (arc i) @ ap (ap CDEulerHopfInput.CDEulerHopfInput.read) (raw_mark i) @ b i) z).
Defined.
End Signed.
End CDNormalizerConeHopfReader.
