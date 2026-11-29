From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags EquatorPolygon.
Require SquareCapSectors CapSectorCode CalibratedAngularEdges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareSharedCode.
Local Notation Rb := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Local Notation code := SharedAngularCode.SharedAngularCode.code.
Local Notation valid := SharedAngularCode.SharedAngularCode.valid.
Section Flag.
Context `{Univalence}(T:Rb)(i:axes T)(d:diags T).
Local Notation V := (signs T i).
Local Notation L := (signs T).
Local Notation F := (FlagNormalChart.FlagNormalChart.f Bool V).
Local Notation G := (FlagNormalChart.FlagNormalChart.g Bool V).
Local Notation small := (FlagNormalChart.FlagNormalChart.subdivision_join Bool V).
Local Notation tag := (@AngularCapLift.AngularCapLift.color V).
Local Definition model : code F G small.
Proof.
 intro x. exists (tag x). destruct x as [[a b]|[n|u]];reflexivity.
Defined.
Local Definition mo (b:Bool):valid F G small model b (SquareCapSectors.SquareCapSectors.start T i b).
Proof. intros [[n u]|[n|u]] w; exists w; apply concat_p1. Defined.
Local Notation poly b := (SquareCapSectors.SquareCapSectors.polygon T i d b).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation sub := (SquareFlagCompression.SquareFlagCompression.sub T i).
Local Definition mesh := ltac:(
 let h:=eval cbv beta iota zeta delta [SquareCapSectors.SquareCapSectors.polygon] in (poly true) in
 lazymatch h with @AngularSector.AngularSector.push ?N ?E ?W ?K ?Y ?l ?r ?s ?t ?e ?v ?p ?q ?f ?g ?same _ _ =>
 exact (SharedAngularCode.SharedAngularCode.forward l r s t e v p q f g same model) end).
Local Definition mesh_ok (b:Bool):valid (square_source L i) (square_target L i) (j^-1 o sub) mesh b (poly b).
Proof. unfold mesh,SquareCapSectors.SquareCapSectors.polygon. apply SharedAngularCode.SharedAngularCode.forward_valid. apply mo. Defined.
Context (hv:IsHSet(flag_vertex (signed_axis_presentation (axes T) L))).
Local Notation raw b := (SquareCapSectors.SquareCapSectors.raw T i d b hv).
Definition labels := ltac:(
 let h:=eval cbv beta iota zeta delta [SquareCapSectors.SquareCapSectors.raw] in (raw true) in
 lazymatch h with @CapPolygonSectors.CapPolygonSectors.from_polygon ?H ?I ?S ?B ?hi ?hs ?hl ?hv ?lab ?edge
 ?N ?K ?Y ?l ?r ?es ?ns ?p ?q ?read _ _ =>
 exact (@CapSectorCode.CapSectorCode.labels H I S B hi hs hl hv lab edge N K V l r es ns p q read mesh) end).
Definition complete (b:Bool) : valid _ _ _ labels b (raw b).
Proof. unfold labels,SquareCapSectors.SquareCapSectors.raw. apply CapSectorCode.CapSectorCode.covers,mesh_ok. Defined.
Local Notation nodes := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation square_nodes := (SquareCapSectors.SquareCapSectors.square_vertices T i).
Definition on_labels (z:((Bool*V)+(Bool+V))%type):(labels (square_nodes (nodes z))).1=tag z :=
 ap (fun v=>(model (nodes^-1 v)).1) (eissect square_nodes (nodes z)) @ ap (fun x=>(model x).1) (eissect nodes z).
End Flag.
End SquareSharedCode.
