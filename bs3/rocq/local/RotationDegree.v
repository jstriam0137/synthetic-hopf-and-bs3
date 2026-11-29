Require OctahedralAction.
From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces Require Import Spheres Finite.Fin.
From HoTT.Truncations Require Import Constant.
From HoTT.Algebra.Groups Require Import Group.
Require Import FlagCells FlagDisk FlagOrientation SignedFlags SignedAntipode FlagParity.
Require RotationTorsors.
Local Open Scope path_scope.
Module RotationDegree.
Module R := RotationTorsors.RotationTorsors.
Module S := SignedFlags.
Local Definition flags (I:Type)(L:I->Type) := flag_triangle (signed_axis_presentation I L).
Local Definition relabel {I J:Type} (e:I<~>J) {L:I->Type}{M:J->Type}
 (h: forall j, L (e^-1 j) <~> M j) (c:flags I L) : flags J M :=
 ((fun j => h j (fst c.1 (e^-1 j)), e (snd c.1)); (e c.2.1; fun q=>c.2.2 (equiv_inj e q))).
Local Definition relabel_path `{Univalence} {I J:Type} (e:I<~>J)
 {L:I->Type}{M:J->Type} (h:forall j, L (e^-1 j) <~> M j) :
 {p: signed_axis_presentation I L = signed_axis_presentation J M &
     transport flag_triangle p == relabel e h}.
Proof.
 revert M h. induction J, e using equiv_induction. intros M h.
 set (B:={N : I -> Type & forall j, L j <~> N j}).
 assert (b:Contr B).
 { exact (contr_equiv' _ (equiv_sig_coind (fun _ : I => Type) (fun j N=>L j<~>N))^-1). }
 pose (z:= path_ishprop ((L;fun _=>equiv_idmap):B) ((M;h):B)).
 pose (P:=fun w:B=>{p:signed_axis_presentation I L=signed_axis_presentation I w.1 &
    transport flag_triangle p == relabel equiv_idmap w.2}).
 refine (transport P z _). exists 1. intros [[f m] [j ne]]. cbn.
 apply (ap (exist _ (f,m))). apply path_sigma_hprop. reflexivity.
Defined.

Section Degrees.
Context `{Univalence}.
Local Definition P (T:R.base):=signed_axis_presentation (R.axes T) (R.signs T).
Local Definition enum_axes : S.Axis <~> R.axes R.origin := R.axes_at_origin^-1 oE S.three_axes^-1.
Local Definition qpath := relabel_path enum_axes (M:=R.signs R.origin) (L:=fun _=>Bool)
 (fun i=>(R.signs_at_origin i)^-1%equiv).
Local Definition number_path : full_presentation = P R.origin :=
 S.signed_coordinates_with_faces.1 @ qpath.1.
Local Definition label (c:flag_triangle full_presentation) :=
 S.lf_equiv (S.numbered_face_equiv c).
Local Definition lift_flag (c:flag_triangle full_presentation) : flag_triangle (P R.origin) :=
 relabel enum_axes (fun i=>(R.signs_at_origin i)^-1%equiv) (label c).
Local Definition lift_flag_beta (c:flag_triangle full_presentation) :
 transport flag_triangle number_path c=lift_flag c.
Proof.
 refine (transport_pp flag_triangle _ _ _ @ _).
 refine (ap (transport flag_triangle qpath.1) (S.signed_coordinates_with_faces.2 c) @ _).
 apply qpath.2.
Defined.
Local Definition corner_at (T:R.base) (t:T.1.1) (c:flag_triangle (P T)) (i:R.axes T)
 : OctahedralAction.OctahedralAction.vertex := (fst c.1 i).1.1 t.
Local Definition determinant (T:R.base) (t:T.1.1) (c:flag_triangle (P T)) (k:R.axes T) :=
 R.positive_frame (corner_at T t c c.2.1) (corner_at T t c (snd c.1)) (corner_at T t c k).
Local Definition oriented (T:R.base) (c:flag_triangle (P T)) :=
 {k:R.axes T & forall t:T.1.1, determinant T t c k=true}.
Local Definition verts_at_id (i:R.axes R.origin) (l:R.signs R.origin i) :
 l.1.1 R.identity=(R.axes_at_origin i,R.signs_at_origin i l).
Proof.
 apply path_prod; [exact (ap (fun a:R.axes R.origin=>a.1 R.identity) l.2)|reflexivity].
Defined.
Local Definition sign_at (t:R.rotation) (v:R.vertices R.origin) :
 v.1 t = R.act t (v.1 R.identity).
Proof.
 refine (ap v.1 _ @ v.2 t R.identity).
 exact (@grp_unit_r R.rotation_group t)^.
Defined.
Local Definition determinant_at (t:R.rotation) (c:flag_triangle (P R.origin)) (k:R.axes R.origin) :
 determinant R.origin t c k = determinant R.origin R.identity c k.
Proof.
 unfold determinant,corner_at. rewrite !(sign_at t).
 apply R.preserves_orientation.
Defined.
Local Definition bare_corner (c:flag_triangle full_presentation) (i:S.Axis) : OctahedralAction.OctahedralAction.vertex :=
 (S.three_axes^-1 i, fst (label c).1 i).
Local Definition corner_beta (c:flag_triangle full_presentation) (i:S.Axis):
 corner_at R.origin R.identity (lift_flag c) (enum_axes i)=bare_corner c i.
Proof.
 unfold corner_at. refine (verts_at_id _ _ @ _).
 apply path_prod.
 - exact (eisretr R.axes_at_origin (S.three_axes^-1 i)).
 - refine (eisretr (R.signs_at_origin (enum_axes i)) _ @ _).
   apply (ap (fst (label c).1)). apply eissect.
Defined.
Local Definition bare_det (c:flag_triangle full_presentation)(k:S.Axis) :=
 R.positive_frame (bare_corner c (label c).2.1) (bare_corner c (snd (label c).1)) (bare_corner c k).
Local Definition det_beta (c:flag_triangle full_presentation) (k:S.Axis) :
 determinant R.origin R.identity (lift_flag c) (enum_axes k) = bare_det c k.
Proof.
 unfold determinant,bare_det. change (
 R.positive_frame (corner_at R.origin R.identity (lift_flag c) (enum_axes (label c).2.1))
 (corner_at R.origin R.identity (lift_flag c) (enum_axes (snd (label c).1)))
 (corner_at R.origin R.identity (lift_flag c) (enum_axes k)) = bare_det c k).
 rewrite !corner_beta. reflexivity.
Defined.
Local Definition det_parity (c:flag_triangle full_presentation) (k:S.Axis):
 bare_det c k=true -> odd_chamber c=false.
Proof.
 destruct c as [[]|[]], k; cbn; intros e; try reflexivity; discriminate.
Qed.
Local Definition root_det : bare_det (inr tt) S.x2 =true := idpath.

Local Definition frame_equiv : flag_triangle full_presentation <~> flag_triangle (P R.origin) :=
 equiv_path _ _ (ap flag_triangle number_path).
Local Definition frame_beta (n:flag_triangle full_presentation) : frame_equiv n=lift_flag n :=
 ltac:(refine (_ @ lift_flag_beta n); unfold frame_equiv; destruct number_path; reflexivity).
Local Definition sphere_equiv := equiv_path _ _ (ap flag_realization number_path).
Local Definition chamber_chart := numeric_flag_sphere oE sphere_equiv^-1.
Local Definition sat_self (a:flag_triangle full_presentation) : same_face a a=true.
Proof. destruct a as [[]|[]]; reflexivity. Qed.
Local Definition sat_eq (a b:flag_triangle full_presentation) : same_face a b=true -> a=b.
Proof. destruct a as [[]|[]], b as [[]|[]]; intros e; try reflexivity; discriminate. Qed.
Record Mark (T:R.base) := mark {
 selected : flag_triangle (P T);
 selector : flag_triangle (P T)->Bool;
 characteristic : forall f, (selector f=true) <-> (selected=f);
 orientation : oriented T selected }.
Arguments selected {T} _.
Arguments selector {T} _ _.
Arguments characteristic {T} _ _.
Arguments orientation {T} _.
Local Definition base_mark : Mark R.origin.
Proof.
 snapply (mark R.origin).
 - exact (frame_equiv (inr tt)).
 - exact (fun v=>same_face (inr tt) (frame_equiv^-1 v)).
 - intro v. split.
   + intro h. exact (ap frame_equiv (sat_eq _ _ h) @ eisretr frame_equiv v).
   + intros []. rewrite eissect. apply sat_self.
 - exists (enum_axes S.x2). intro t. rewrite frame_beta.
   exact (determinant_at t _ _ @ det_beta _ _ @ root_det).
Defined.
Local Definition local_mark (T:R.base) : merely (Mark T).
Proof. destruct T as [T p]. strip_truncations. destruct p. exact (tr base_mark). Defined.
Local Definition mark_index (m:Mark R.origin) := frame_equiv^-1 (selected m).
Local Definition map_characteristic (m:Mark R.origin) (f:flag_triangle full_presentation):
 selector m (transport flag_triangle number_path f) = same_face (mark_index m) f.
Proof.
 change (selector m (transport flag_triangle number_path f) = same_face (mark_index m) f).
 assert (re : frame_equiv f=transport flag_triangle number_path f).
 { exact (frame_beta f @ (lift_flag_beta f)^). }
 rewrite <- re.
 generalize (idpath (selector m (frame_equiv f))). generalize (selector m (frame_equiv f)) at 1 3. intros [] s.
 - pose (p:=fst (characteristic m _) s^).
   assert (q:mark_index m=f) by exact (ap frame_equiv^-1 p @ eissect frame_equiv f). rewrite q. symmetry. apply sat_self.
 - generalize (idpath (same_face (mark_index m) f)). generalize (same_face (mark_index m) f) at 1 3. intros [] e; [|reflexivity].
   pose (q:=sat_eq _ _ e^).
   pose (p:=(eisretr frame_equiv (selected m))^ @ ap frame_equiv q).
   pose (z:=snd (characteristic m _) p). exact (s @ z).
Defined.
Local Definition mark_even (m:Mark R.origin) : odd_chamber (mark_index m)=false.
Proof.
 destruct (orientation m) as [k h].
 pose (n:=mark_index m).
 pose (i:=enum_axes^-1 k).
 refine (det_parity n i _).
 refine ((det_beta n i)^ @ _).
 pose (p:= (frame_beta n)^ @ eisretr frame_equiv (selected m)).
 refine (ap (fun c=>determinant R.origin R.identity c (enum_axes i)) p @ _).
 exact (ap (determinant R.origin R.identity (selected m)) (eisretr enum_axes k) @ h R.identity).
Defined.
Local Definition marked_map {Y:Type}(T:R.base) (m:Mark T) (c:{y:Y & idpath y=idpath y}) :=
 flag_spike_map (P T) (selector m) c.1 c.2.
Local Definition root_selection : same_face (inr tt)=station_flag k0.
Proof. apply path_forall. intros [[]|[]]; reflexivity. Defined.
Local Definition marked_in_chart {Y:Type}(m:Mark R.origin)(c:{y:Y & idpath y=idpath y}):
 marked_map R.origin m c o sphere_equiv = SignedAntipode.numeric_coordinates Y c.
Proof.
 refine (path_forall _ _ (flag_spike_change number_path _ c.1 c.2) @ _).
 refine (ap (fun s=>flag_spike_map full_presentation s c.1 c.2) (path_forall _ _ (map_characteristic m)) @ _).
 refine (ap (flag_cells_equiv full_presentation Y)^-1 (numeric_chamber_parity c.1 c.2 (mark_index m)) @ _).
 rewrite mark_even. exact (ap (fun s=>flag_spike_map full_presentation s c.1 c.2) root_selection).
Defined.
Local Definition closed_value {Y:Type}(g:Sphere 2 -> Y) :=
 (SignedAntipode.numeric_coordinates Y)^-1 (g o numeric_flag_sphere).
Local Definition marked_chart {Y:Type}(g:Sphere 2->Y)(m:Mark R.origin) :
 marked_map R.origin m (closed_value g) = g o chamber_chart.
Proof.
 pose (p:=marked_in_chart m (closed_value g) @ eisretr (SignedAntipode.numeric_coordinates Y) (g o numeric_flag_sphere)).
 apply path_forall. equiv_intro sphere_equiv x.
 exact (ap10 p x @ ap (g o numeric_flag_sphere) (eissect sphere_equiv x)^).
Defined.
Local Definition trial {Y:Type} (g:Sphere 2->Y)(T:R.base)(m:Mark T) :
 Tr 0 (flag_realization (P T)->Y) := tr (marked_map T m (closed_value g)).
Local Definition trial_constant {Y:Type} (g:Sphere 2->Y)(T:R.base) : WeaklyConstant (trial g T).
Proof. destruct T as [T p]. unfold WeaklyConstant. strip_truncations. destruct p.
 intros a b. apply (ap tr). exact (marked_chart g a @ (marked_chart g b)^).
Defined.
Definition component {Y:Type} (g:Sphere 2->Y)(T:R.base) : Tr 0 (signed_axis_sphere (R.axes T) (R.signs T)->Y) :=
 merely_rec_hset (trial g T) (wc:=trial_constant g T) (local_mark T).
Definition component_charts {Y:Type} (g:Sphere 2->Y)(T:R.base) :
 merely {e:signed_axis_sphere (R.axes T) (R.signs T)<~>Sphere 2 & component g T=tr (g o e)}.
Proof.
 destruct T as [T q]. strip_truncations. destruct q. apply tr. exists chamber_chart.
 unfold component. refine (ap _ (path_ishprop (local_mark _) (tr base_mark)) @ _).
 exact (ap tr (marked_chart g base_mark)).
Defined.
End Degrees.
End RotationDegree.
