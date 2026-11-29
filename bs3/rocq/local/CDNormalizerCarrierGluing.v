Require CDEulerCoordinates CDNormalizerCarrierColumns.
(** A pair of marked cone panels reads the global longitude once their
    induced cap paths agree at the two common poles. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerConeCoordinates CDNormalizerConeImage CDNormalizerConeFilling CDNormalizerCarrierRead.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierGluing.
Local Notation act:=CDRelativeSquareMap.CDRelativeSquareMap.act.
Local Notation arc:=CDEulerHopfInput.CDEulerHopfInput.arc.
Local Notation at_longitude:=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.at_longitude.
Local Notation canonical:=CDCanonicalPanel.CDCanonicalPanel.canonical.
Local Notation carrier_leg:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.leg.
Local Notation carrier_mark:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark.
Local Notation circle_read:=CDEulerCoordinates.CDEulerCoordinates.read.
Local Notation close:=CDCanonicalPanel.CDCanonicalPanel.close.
Local Notation close_restrict:=CDNormalizerGlobalPanel.CDNormalizerGlobalPanel.close_restrict.
Local Notation cone_value:=CDNormalizerConeHopfReader.CDNormalizerConeHopfReader.value.
Local Notation disk:=CDCanonicalPanel.CDCanonicalPanel.disk.
Local Notation disk_image:=CDNormalizerConeImage.CDNormalizerConeImage.disk_image.
Local Notation fixed_path:=CDRelativeSquareMap.CDRelativeSquareMap.fixed_path.
Local Notation index_longitude:=CDNormalizerConeHopfReader.CDNormalizerConeHopfReader.index_longitude.
Local Notation input_read:=CDEulerUniformSquare.CDEulerUniformSquare.input_read.
Local Notation longitude:=CDEulerHopfInput.CDEulerHopfInput.longitude.
Local Notation longitude_square:=CDCanonicalPanel.CDCanonicalPanel.square.
Local Notation map_panel:=CDNormalizerConeReader.CDNormalizerConeReader.map_panel.
Local Notation map_panel_compose:=CDNormalizerConeReader.CDNormalizerConeReader.compose.
Local Notation marked:=CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked.
Local Notation native_type:=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.native_type.
Local Notation normalize_panel:=CDNormalizerConeImage.CDNormalizerConeImage.normalize.
Local Notation north_pole_cap:=CDCanonicalPanel.CDCanonicalPanel.north.
Local Notation panels:=CDNormalizerConeReader.CDNormalizerConeReader.panels.
Local Notation read_map:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map.
Local Notation reads:=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.reads.
Local Notation relative:=CDCanonicalPanel.CDCanonicalPanel.relative.
Local Notation relative_canonical:=CDNormalizerGlobalPanel.CDNormalizerGlobalPanel.relative_canonical.
Local Notation restrict:=CDCanonicalPanel.CDCanonicalPanel.restrict.
Local Notation send_panel:=CDCanonicalPanel.CDCanonicalPanel.send_panel.
Local Notation south_pole_cap:=CDCanonicalPanel.CDCanonicalPanel.south.
Local Notation sphere_read:=CDEulerHopfInput.CDEulerHopfInput.read.
Local Notation A:=(Sphere@{Set} 0).
Local Notation T:=(Susp@{Set} Unit).
Section FromCones.
Context `{Univalence}.
Context (d:native_type).
Let output (s:Susp A):=at_longitude d s (longitude s)
  (input_read A Bool equiv_S0_Bool s).
Local Instance iso:IsEquiv circle_read:=
  equiv_isequiv (emap Susp equiv_S0_Bool^-1 oE equiv_join_susp Bool).
Let value (k:A)(i:T):=cone_value k i.
Let pick (s:Susp A)(q:Join Bool Bool)(j:circle_read q=s):at_longitude d s q j=output s:=
  ap (fun w:hfiber circle_read s=>at_longitude d s w.1 w.2)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ circle_read iso) s) (q;j)
       (longitude s;input_read A Bool equiv_S0_Bool s)).
Let coordinate (k:A)(i:T):=reads d k i @ pick _ _ (index_longitude k i).
Let square:=ltac:(let t:=type of (coordinate North North) in
  lazymatch t with @paths _ (_ _ _ _ _ _ (_ _ _ _ _ _ (?r _ _))) _ => exact r end).
Let rd:=ltac:(let t:=type of (coordinate North North) in
  lazymatch t with @paths _ (_ _ _ _ _ _ (_ _ _ _ (?f _ _) _ _)) _ => exact f end).
Let reading (k:A)(z:panels (fun i=>arc (value k i))):=
  normalize_panel k (map_panel sphere_read (fun i=>arc (value k i))
    (fun i=>merid (chamber_inclusion k i)) (rd k) z).
Let leg (i:T):=carrier_leg true false (susp_to_join Unit i).
Let emb (k:A):=read_map Bool Bool (S0_to_Bool k).
Let mark (k:A) (i:T):=carrier_mark (S0_to_Bool k) true false (susp_to_join Unit i).
Context (panel:panels leg).
Let mapped (k:A):=map_panel (emb k) leg (fun i=>arc (value k i)) (mark k) panel.
Context (image:forall (k:A)(i:T),(mapped k).1 i=square k i).
Let capN (k:A):=(image k North)^ @ fst (mapped k).2.
Let capS (k:A):=(image k South)^ @ snd (mapped k).2.
Context (north:forall k:A,capN k=capN North)(south:forall k:A,capS k=capS North).
Let signed (k:A):panels (fun i=>arc (value k i)):=(square k;(capN North,capS North)).
Let agrees (k:A):signed k=mapped k:=
  fixed_path (signed k) (mapped k) (fun i=>(image k i)^) (north k) (south k).
Let source (k:A):=reading k (signed k).
Let euler:@relative (Susp A) longitude_square North South north_pole_cap south_pole_cap:=
  (output;((coordinate North North)^ @ fst (source North).2,
           (coordinate North South)^ @ snd (source North).2)).
Local Definition hpoint (k:A)(i:T):
  (restrict longitude_square euler k).1 i=(source k).1 i.
Proof.
  cbv beta iota zeta delta [restrict euler source reading
    normalize_panel map_panel
    act signed square pr1].
  exact (coordinate k i)^.
Defined.
Local Definition htop (k:A):hpoint k North @ fst (source k).2=fst euler.2:=1.
Local Definition hbot (k:A):hpoint k South @ snd (source k).2=snd euler.2:=1.
Let chamber (k:A):restrict longitude_square euler k=source k:=
  @fixed_path _ T
    (fun i=>longitude_square (chamber_inclusion k i)) North South _ _
    (restrict longitude_square euler k)
    (source k) (hpoint k) (htop k) (hbot k).
Local Instance cone:Contr (Join (Join Bool Bool) Unit):=
  contr_equiv (Join Unit (Join Bool Bool)) (equiv_join_sym Unit (Join Bool Bool)).
Let filled (k:A):reading k (mapped k)=send_panel k (center disk).
Proof.
  refine (ap (normalize_panel k) (map_panel_compose (emb k) sphere_read leg _ _ (mark k) (rd k) panel) @ _).
  exact (disk_image leg k ((sphere_read o emb k;(1,1));
    fun i=>ap_compose (emb k) sphere_read (leg i) @ ap (ap sphere_read) (mark k i) @ rd k i) panel).
Defined.
Definition compare:marked=output.
Proof.
  assert (p:euler=canonical A).
  { refine (close_restrict longitude_square euler @ ap (close longitude_square) (path_forall _ _ _)).
    intro k. exact (chamber k @ ap (reading k) (agrees k) @ filled k). }
  exact (ap pr1 (relative_canonical @ p^)).
Defined.
End FromCones.
End CDNormalizerCarrierGluing.
