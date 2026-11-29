From HoTT Require Import Basics Types Pointed Cubical.PathSquare.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1 CayleyDickson.
From HoTT.Spaces Require Import Spheres Circle.
From Octonionic Require Import BRDiamond BRDiamondNaturality.
Require CDProjectiveHopfWeyl HopfStage CDRelativeSquareMap.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDBRLongitudeHemisphere.
Module P:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.
Module M:=CDRelativeSquareMap.CDRelativeSquareMap.
Local Notation C:=(Sphere@{Set} 1).
Local Notation I:=chamber_interval@{Set}.
Local Notation m:=sgop_s1.
Local Notation neg:=HopfStage.complex_neg.
Local Notation bar:=HopfStage.complex_conj.
Inductive boundary_side:= upper_side | lower_side | diagonal_side.
Section Longitude.
Context `{Univalence}.
Local Instance circle_type:IsTrunc 1 C:=istrunc_equiv_istrunc _ equiv_S1_Circle^-1.
Let ra (u:C):IsEquiv (fun c=>m c u):=isequiv_hspace_right_op u.
Definition angle (x y:C):C:=P.angle C C m ra (neg x) y.
Let right (u:C):C<~>C:=Build_Equiv _ _ (fun c=>m c u) (ra u).
Definition upper (z:C):angle South z=z.
Proof. apply (equiv_inj (right North)). exact (eisretr (right North) z @ (rightidentity_s1 z)^). Defined.
Definition lower (z:C):angle z North=susp_neg (Sphere 0) z.
Proof.
  apply (equiv_inj (right (neg z))). refine (eisretr (right (neg z)) North @ _).
  refine ((HopfStage.complex_left_inverse (neg z))^ @ _).
  apply (ap (fun u=>m u (neg z))).
  change (functor_susp HopfStage.real_neg (susp_neg (Sphere 0) (bar z))=susp_neg (Sphere 0) z).
  refine ((susp_neg_natural HopfStage.real_neg (bar z))^ @ _).
  apply (ap (susp_neg (Sphere 0))).
  exact (@CayleyDickson.involutive_conjugate_susp _ HopfStage.real_neg (susp_neg_inv Empty) z).
Defined.
Definition diagonal (z:C):angle z z=South.
Proof.
  apply (equiv_inj (right (neg z))). refine (eisretr (right (neg z)) z @ _).
  refine ((leftidentity_s1 z)^ @ _).
  exact (ap011 m (HopfStage.complex_neg_id North)^ (HopfStage.complex_neg_id z)^).
Defined.
Let rev:C->C:=susp_neg (Sphere 0).
Let shift (k:@North (Sphere 0)=North)(z:C):z=z:=
  (leftidentity_s1 z)^ @ ap (fun x=>m x z) k @ leftidentity_s1 z.
Let shift_unit (k:@North (Sphere 0)=North):shift k North=k.
Proof.
  unfold shift. change ((1 @ ap (fun x=>m x North) k) @ 1=k).
  rewrite concat_p1,concat_1p.
  pose proof (concat_Ap rightidentity_s1 k) as u.
  change (ap (fun x=>m x North) k @ 1=1 @ ap idmap k) in u.
  rewrite concat_p1,concat_1p,ap_idmap in u. exact u.
Defined.
Definition lower_mark (s:C):angle s North=rev s:=
  lower s @ shift ((lower South)^ @ upper North) (rev s).
Definition lower_south:lower_mark South=upper North.
Proof. unfold lower_mark. rewrite shift_unit. apply concat_p_Vp. Defined.
Definition diagonal_mark (s:C):angle s s=South:=
  diagonal s @ ((diagonal North)^ @ lower_mark North).
Definition diagonal_north:diagonal_mark North=lower_mark North:=concat_p_Vp _ _.
(** For the right vertex of the vertical chamber cylinder, both
    calibrations take its varying longitude to the reversed arc of the
    same hemisphere. This equality is uniform in the entire arc. *)
Definition lower_arc {s:C}(p:North=s):
  ap (angle s) p @ diagonal_mark s = lower_mark s @ (ap rev p)^.
Proof. destruct p. exact (concat_1p _ @ diagonal_north @ (concat_p1 _)^). Defined.
Definition upper_arc {s:C}(p:North=s):
  ap (angle South) p @ upper s=upper North @ p.
Proof. destruct p. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Definition diagonal_south:diagonal_mark South=upper South.
Proof.
  pose (p:=@merid (Sphere 0) North).
  apply (cancelL (ap (angle South) p)).
  refine (lower_arc p @ _ @ (upper_arc p)^).
  refine (lower_south @@ _).
  exact (ap inverse (@Susp_rec_beta_merid (Sphere 0) C South North
    (fun a=>(merid a)^) North) @ inv_V p).
Defined.
Section ClosedHalf.
Variable k:Sphere@{Set} 0.
Let ch:I->C:=chamber_inclusion k.
Let between (i j:I):i=j:=path_contr i j.
Let fixed (i:I):between i i=1:=path_ishprop _ _.
Let mirror:I->I:=susp_neg Unit.
(** A whole BR longitude chart on either closed semicircle lifts into
    the same semicircle. Its meridian label in the disk is the right
    coordinate. The left coordinate acts through this chosen path. *)
Definition longitude_lift (i j:I):angle (ch i) (ch j)=ch j:=
  ap (fun y=>angle (ch y) (ch j)) (between i South) @ upper (ch j).
Definition lift_upper (j:I):longitude_lift South j=upper (ch j).
Proof. unfold longitude_lift. rewrite fixed. apply concat_1p. Defined.
Definition lift_lower (i:I):
  (longitude_lift i North @ ap ch (between North (mirror i))) @
    (susp_neg_natural (fun _:Unit=>k) i)^ = lower_mark (ch i).
Proof.
  destruct (between South i). rewrite lift_upper.
  change ((upper North @ ap ch (between North North)) @ 1=lower_mark South).
  rewrite fixed, !concat_p1. exact lower_south^.
Defined.
Definition lift_diagonal (i:I):
  longitude_lift i i @ ap ch (between i South)=diagonal_mark (ch i).
Proof.
  destruct (between South i). rewrite lift_upper,fixed,concat_p1. exact diagonal_south^.
Defined.
Let on_disk:=Join_rec (fun _:I=>@North I) (fun _:I=>@South I)
  (fun (_ j:I)=>merid j).
Let in_sphere:=functor_susp ch o on_disk.
Let in_join:=functor_join (neg o ch) ch.
Let in_picture:=P.picture C C m ra o in_join.
Definition longitude_chart:in_picture==in_sphere.
Proof.
  snapply Join_ind_FFlFFr; try reflexivity. intros i j.
  apply equiv_p1_1q. unfold in_join,on_disk.
  rewrite functor_join_beta_jglue,Join_rec_beta_jglue,functor_susp_beta_merid.
  unfold P.picture. rewrite Join_rec_beta_jglue. exact (ap merid (longitude_lift i j)).
Defined.
Let raw:Type:=(I*I->C)%type.
Let edge_point (e:boundary_side)(i:I):I*I:=
  match e with upper_side=>(South,i)|lower_side=>(i,North)|diagonal_side=>(i,i) end.
Let edge_value (e:boundary_side)(i:I):C:=
  match e with upper_side=>ch i|lower_side=>rev (ch i)|diagonal_side=>South end.
Let marking (f:raw):=forall e i, f(edge_point e i)=edge_value e i.
Let edges:Type:=sig marking.
Let compatible (v:edges):Type:=
  ((v.2 lower_side South=v.2 upper_side North)*
   ((v.2 diagonal_side North=v.2 lower_side North)*
    (v.2 diagonal_side South=v.2 upper_side South)))%type.
Local Instance compatible_prop (v:edges):IsHProp (compatible v).
Proof. unfold compatible. exact _. Defined.
Definition marked_chart:=sig compatible.
Let original_labels (p:I*I):=angle (ch (fst p)) (ch (snd p)).
Let original_edges:edges.
Proof.
  exists original_labels. intros [| |] i.
  - exact (upper (ch i)).
  - exact (lower_mark (ch i)).
  - exact (diagonal_mark (ch i)).
Defined.
Definition genuine_chart:marked_chart:=
  (original_edges;(lower_south,(diagonal_north,diagonal_south))).
Let disk_labels (p:I*I):=ch (snd p).
Let disk_edges:edges.
Proof.
  exists disk_labels. intros [| |] i.
  - reflexivity.
  - exact (ap ch (between North (mirror i)) @ (susp_neg_natural (fun _:Unit=>k) i)^).
  - exact (ap ch (between i South)).
Defined.
Definition hemisphere_chart:marked_chart.
Proof.
  exists disk_edges. split.
  - change (ap ch (between North North) @ 1=1).
    rewrite fixed. reflexivity.
  - split.
    + change (ap ch (between North South)=ap ch (between North South) @ 1).
      exact (concat_p1 _)^.
    + change (ap ch (between South South)=1). rewrite fixed. reflexivity.
Defined.
Let compare_edges (f g:raw)(p:f=g)(u:marking f)(v:marking g)
  (e:forall side i,ap10 p (edge_point side i) @ v side i=u side i):
  ((f;u)=(g;v):>edges).
Proof.
  destruct p. apply (path_sigma' _ 1). apply path_forall. intro s.
  apply path_forall. intro i. exact ((e s i)^ @ concat_1p _).
Defined.
(** Equality of the entire marked panels, including all three endpoint
    identifications. Applying a construction to this equality retains
    its computed paths at both ends of the semicircle. *)
Definition relative_chart:genuine_chart=hemisphere_chart.
Proof.
  apply path_sigma_hprop.
  refine (compare_edges original_labels disk_labels
    (path_forall _ _ (fun p=>longitude_lift (fst p) (snd p))) _ _ _).
  intros [| |] i; rewrite ap10_path_forall.
  - exact (concat_p1 _ @ lift_upper i).
  - exact ((concat_pp_p _ _ _)^ @ lift_lower i).
  - exact (lift_diagonal i).
Defined.
End ClosedHalf.
Let draw:=P.picture C C m ra o functor_join neg (idmap:C->C).
Let edge (x y:C):ap draw (jglue x y)=merid (angle x y).
Proof.
  unfold draw. rewrite ap_compose,functor_join_beta_jglue.
  exact (Join_rec_beta_jglue (fun _:C=>North) (fun _:C=>South)
    (fun u v:C=>merid (P.angle C C m ra u v)) (neg x) y).
Defined.
Definition picture {x x' y y':C} (d:Diamond x x' y y'):=
  map_oriented_square draw (edge x y) (edge x' y') (edge x y') (edge x' y) d.
Definition north_cap:picture (br_diamond (Sphere 0) North)=sq_path 1:=
  map_vertical_cap draw (edge South North) (edge North North).
Definition south_cap:picture (br_diamond (Sphere 0) South)=
  sq_path (concat_pV _ @ (concat_pV _)^):=
  map_horizontal_cap draw (edge South North) (edge South South).
Definition marked_square (s:C):=
  PathSquare (@merid C North) (@merid C South)^ (merid s) (merid (rev s))^.
Definition marked (s:C):marked_square s:=
  sq_GGGG (ap merid (upper North)) (ap (fun u:C=>(merid u)^) (diagonal_mark s))
    (ap merid (upper s)) (ap (fun u:C=>(merid u)^) (lower_mark s))
    (picture (br_diamond (Sphere 0) s)).
Local Definition change_v {a b a' b':C}(p:a=a')(q:b=b'):
  sq_GGGG (ap merid p) (ap (fun u:C=>(merid u)^) q)
    (ap merid p) (ap (fun u:C=>(merid u)^) q)
    (sq_path (idpath (merid a @ (merid b)^)))=sq_path 1.
Proof. destruct p,q. reflexivity. Defined.
Local Definition change_h {a b a' b':C}(p:a=a')(q:b=b'):
  sq_GGGG (ap merid p) (ap (fun u:C=>(merid u)^) q)
    (ap merid q) (ap (fun u:C=>(merid u)^) p)
    (sq_path (concat_pV (merid a) @ (concat_pV (merid b))^))=
  sq_path (concat_pV _ @ (concat_pV _)^).
Proof. destruct p,q. reflexivity. Defined.
Local Definition mark_v {a b a' b':C}
  {z:PathSquare (merid a) (merid b)^ (merid a) (merid b)^}(u:z=sq_path 1)
  (p:a=a')(q r:b=b')(h:q=r):
  sq_GGGG (ap merid p) (ap (fun x:C=>(merid x)^) q) (ap merid p)
    (ap (fun x:C=>(merid x)^) r) z =sq_path 1.
Proof. destruct u^. destruct h^. apply change_v. Defined.
Local Definition mark_h {a b a' b':C}
  {z:PathSquare (merid a) (merid b)^ (merid b) (merid a)^}
  (u:z=sq_path (concat_pV _ @ (concat_pV _)^))
  (p:a=a')(q r:b=b')(s:a=a')(h:q=r)(i:s=p):
  sq_GGGG (ap merid p) (ap (fun x:C=>(merid x)^) q) (ap merid r)
    (ap (fun x:C=>(merid x)^) s) z =sq_path (concat_pV _ @ (concat_pV _)^).
Proof. destruct u^. destruct h^,i^. apply change_h. Defined.
Definition marked_north:marked North=sq_path 1:=
  mark_v north_cap (upper North) (diagonal_mark North) (lower_mark North) diagonal_north.
Definition marked_south:marked South=sq_path (concat_pV _ @ (concat_pV _)^):=
  mark_h south_cap (upper North) (diagonal_mark South) (upper South) (lower_mark South)
    diagonal_south lower_south.

Section RelativeCell.
Variable k:Sphere@{Set} 0.
Let ch:I->C:=chamber_inclusion k.
Let panels:Type:=
  {s:forall i:I,marked_square (ch i) &
    ((s North=sq_path 1) * (s South=sq_path (concat_pV _ @ (concat_pV _)^)))%type}.
Variable frame:marked_chart k.
Let f:=frame.1.1.
Let labels:=frame.1.2.
Let layout:M.edges:=((fun _:I=>@North C,fun _:I=>@South C);fun p=>merid(f(fst p,snd p))).
Variable incoming:M.panels layout.
Let unmarked (s:I):=incoming.1 s.
Let whole (s:I):marked_square (ch s):=
  sq_GGGG (ap merid (labels upper_side North)) (ap (fun u:C=>(merid u)^) (labels diagonal_side s))
    (ap merid (labels upper_side s)) (ap (fun u:C=>(merid u)^) (labels lower_side s))
    (unmarked s).
Let whole_north:whole North=sq_path 1:=
  mark_v (fst incoming.2) (labels upper_side North) (labels diagonal_side North)
    (labels lower_side North) (fst (snd frame.2)).
Let whole_south:whole South=sq_path (concat_pV _ @ (concat_pV _)^):=
  mark_h (snd incoming.2) (labels upper_side North) (labels diagonal_side South)
    (labels upper_side South) (labels lower_side South) (snd (snd frame.2)) (fst frame.2).
Definition normalize:panels:=(whole;(whole_north,whole_south)).
End RelativeCell.
Definition panel (k:Sphere@{Set} 0)(frame:marked_chart k):=
  normalize k frame (M.at_edges
    (Join_rec (fun _:I=>@North C) (fun _:I=>@South C) (fun i j=>merid (frame.1.1(i,j))))
    (fun p=>merid (frame.1.1(fst p,snd p)))
    (fun p=>Join_rec_beta_jglue _ _ (fun i j=>merid (frame.1.1(i,j))) (fst p) (snd p))).
(** This equality is relative to both caps. It compares the entire
    normalized BR movie of a closed semicircle with its disk chart. *)
Definition relative_panel (k:Sphere 0):panel k (genuine_chart k)=panel k (hemisphere_chart k):=
  ap (panel k) (relative_chart k).

Section Restriction.
Variable k:Sphere@{Set} 0.
Let ch:I->C:=chamber_inclusion k.
Let inc:=functor_join ch ch.
Let ell (ij:I*I):@North C=South:=merid (angle (ch (fst ij)) (ch (snd ij))).
Let layout:M.edges:=((fun _:I=>@North C,fun _:I=>@South C);ell).
Let raw_actual:M.panels layout:=
  (fun i=>picture (br_diamond (Sphere 0) (ch i));(north_cap,south_cap)).
Let from_interval:M.panels layout:=
  (fun i=>picture (diamond_map ch ch (br_diamond Unit i));
    (ap picture (diamond_map_v ch ch South North North) @ north_cap,
     ap picture (diamond_map_h ch ch South North South) @ south_cap)).
Let included:from_interval=raw_actual.
Proof.
  refine (M.fixed_path from_interval raw_actual (fun i=>ap picture (br_diamond_natural (fun _:Unit=>k) i)) _ _);
    reflexivity.
Defined.
Let j (x y:I):ap inc (jglue x y)=jglue (ch x) (ch y):=functor_join_beta_jglue ch ch x y.
Let b (x y:I):ap (draw o inc) (jglue x y)=ell (x,y):=
  ap_compose inc draw _ @ ap (ap draw) (j x y) @ edge (ch x) (ch y).
Let raw_composed:=M.at_edges (draw o inc) ell (fun ij=>b (fst ij) (snd ij)).
Let composed:from_interval=raw_composed.
Proof.
  refine (M.fixed_path from_interval raw_composed (fun i=>M.compose inc draw
    (j South North) (j i i) (j South i) (j i North)
    (edge South North) (edge (ch i) (ch i)) (edge South (ch i)) (edge (ch i) North)
    (br_diamond Unit i)) _ _).
  - exact (M.compose_vertical inc draw (j South North) (j North North) (edge South North) (edge North North)).
  - exact (M.compose_horizontal inc draw (j South North) (j South South) (edge South North) (edge South South)).
Defined.
Let standard:=Join_rec (fun _:I=>@North C) (fun _:I=>@South C) (fun x y=>ell (x,y)).
Let sb (p:I*I):ap standard (jglue (fst p) (snd p))=ell p:=
  Join_rec_beta_jglue _ _ (fun x y=>ell (x,y)) (fst p) (snd p).
Let raw_standard:=M.at_edges standard ell sb.
Definition raw_restriction:raw_actual=raw_standard.
Proof.
  refine (included^ @ composed @ (M.compute (draw o inc) ell (fun ij=>b (fst ij) (snd ij)))^ @ _).
  exact (M.unique layout _ _ @ M.compute standard ell sb).
Defined.
Local Opaque mark_v mark_h upper lower_mark diagonal_mark diagonal_north diagonal_south
  lower_south picture north_cap south_cap angle.
Definition actual_panel:=normalize k (genuine_chart k) raw_actual.
Definition actual_panel_disk:actual_panel=panel k (hemisphere_chart k):=
  ap (normalize k (genuine_chart k)) raw_restriction @ relative_panel k.
End Restriction.

(** Over a single semicircle the genuine BR square is the vertical
    cylinder on the two longitude curves. This holds over the entire
    interval and fixes both faces in the specified target path space. *)
Let cylinder (s:I):Diamond South s North s:=diamond_v_sq South s (path_contr North s).
Definition chamber (k:Sphere 0)(s:I):
  picture (br_diamond (Sphere 0) (chamber_inclusion k s)) =
  picture (diamond_map (chamber_inclusion k) (chamber_inclusion k) (cylinder s)).
Proof.
  apply ap. refine ((br_diamond_natural (fun _:Unit=>k) s)^ @ _).
  apply ap. apply path_ishprop.
Defined.
End Longitude.
End CDBRLongitudeHemisphere.
