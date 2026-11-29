Require CDEulerHopfInput CDNormalizerCarrierColumns CDNormalizerCarrierLongitude CDNormalizerConeCoordinates.
(** Image of the chosen raw longitude on either closed cone. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerCarrierMarkings CDNormalizerAngularRebase.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierImage.
Import CDNormalizerCarrierRead.CDNormalizerCarrierRead.
Import CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.
Local Notation rebase:=CDNormalizerAngularRebase.CDNormalizerAngularRebase.image.
Local Notation panels:=CDNormalizerConeReader.CDNormalizerConeReader.panels.
Local Notation send:=CDNormalizerConeReader.CDNormalizerConeReader.map_panel.
Local Notation T:=(Susp@{Set} Unit).
Local Notation A0:=(Sphere@{Set} 0).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation L:=(Join@{Set Set Set} Q Unit).
Local Instance closed:Contr L:=contr_equiv (Join Unit Q) (equiv_join_sym Unit Q).
Definition r (i:T):=leg true false (susp_to_join Unit i).
Section Disk.
Context `{Univalence}(h:functor_join negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Definition section (i:T):PathSquare (r North) (r South)^ (r i) (r (susp_neg Unit i))^:=
  sq_GGGG (local_north h hh) (local_south h hh) 1 (local_last i) (original h (susp_to_join Unit i)).
Definition panel:panels r:=(section;(path_contr _ _,path_contr _ _)).
Definition e (k:A0):=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool (S0_to_Bool k).
Definition mk (k:A0)(i:T):=CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark (S0_to_Bool k) true false (susp_to_join Unit i).
Definition on_cone (k:A0):=send (e k) r (fun i=>CDEulerHopfInput.CDEulerHopfInput.arc (CDNormalizerConeHopfReader.CDNormalizerConeHopfReader.value k i))
  (mk k) panel.
Definition image (k:A0)(i:T):(on_cone k).1 i=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.raw_cell (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw h hh) k i.
Proof.
  unfold on_cone,panel,send,CDRelativeSquareMap.CDRelativeSquareMap.act at 1; cbn beta iota zeta delta [pr1].
  unfold section,map_oriented_square,CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.raw_cell,CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw.
  refine (rebase (e k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (carries_north h hh (S0_to_Bool k))
    (carries_south h hh (S0_to_Bool k)) (carries_last k i)
    (original h (susp_to_join Unit i)) _ (reads h (S0_to_Bool k) (susp_to_join Unit i))).
Defined.
End Disk.
End CDNormalizerCarrierImage.

