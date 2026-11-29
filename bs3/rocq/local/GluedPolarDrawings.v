From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Pushout.
Require MarkedCoordinateMaps.
Local Open Scope path_scope.
Module GluedPolarDrawings.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Section Faces.
Context {G T Z Y:Type}(boundary:T*Z->G)(graph:G->Y).
Definition filling (center:T->Y)(radius:forall t z,graph(boundary(t,z))=center t):=
 @Pushout_rec _ _ _ boundary (@fst T Z) Y graph center (fun tz=>radius (fst tz) (snd tz)).
Context (a d:T->Y)(axial:forall t z,graph(boundary(t,z))=a t)
 (diagonal:forall t z,graph(boundary(t,z))=d t)(between:forall t,a t=d t)
 (shared:forall t z,axial t z @ between t=diagonal t z).
Definition homotopy:filling a axial==filling d diagonal.
Proof.
 snapply Pushout_ind;[reflexivity|exact between|]. intros [t z].
 refine (@transport_paths_FlFr _ _ (filling a axial) (filling d diagonal) _ _ _ _ @ _).
 apply moveR_Vp_p_inv.
 exact (whiskerR (@Pushout_rec_beta_pglue _ _ _ boundary (@fst T Z) Y graph a
    (fun tz=>axial (fst tz) (snd tz)) (t,z)) _ @ shared t z @
   (@Pushout_rec_beta_pglue _ _ _ boundary (@fst T Z) Y graph d
    (fun tz=>diagonal (fst tz) (snd tz)) (t,z))^ @ (concat_1p _)^).
Defined.
Definition on_graph (v:G):homotopy(pushl v)=1:=1.
Context (src:Bool->G)(target:Bool->Y)(mark:forall b,graph(src b)=target b).
Definition marked:compare ((filling a axial;mark):maps (pushl o src) target)
                           ((filling d diagonal;mark):maps (pushl o src) target):=
 (homotopy;fun b=>concat_1p _).
End Faces.
End GluedPolarDrawings.
