From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Hopf HSpace HSpaceS1 HomotopyGroup Suspension Join.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.WildCat Require Import Core.
From HoTT.Spaces Require Import Spheres Circle.
Require ProjectivePlane PlaneMonodromy HopfSpinLift HopfStage QuaternionicMultiplicationComparison.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** The two copies of the reflecting coordinate in the Hopf total space
    cancel. On the base the same reflection negates a suspended map. *)
Module SuspendedComplexHopf.
Section Result.
Context `{Univalence}.
Local Definition U := {A:Type@{Set} & merely (A=Sphere@{Set} 0)}.
Local Definition U0 : U := (Sphere 0;tr 1).
Local Definition carrier (i:U) : Type@{Set} := i.1.
Local Definition B (i:U) : pType := [Susp (Susp (carrier i)),North].
Local Definition E (i:U) := pfiber (@ptr 2 (B i)).
Local Definition cover_join (i:U) : E i <~> Join (Susp i.1) (Susp i.1).
Proof.
  apply (PlaneMonodromy.circle_cover_join [Susp i.1,North]).
  refine (Trunc_functor (-1) _ i.2).
  destruct i as [A a]; cbn. intro p. exact (ap (fun T:Type@{Set}=>[Susp T,North]) p).
Defined.
Local Definition swap : @paths Type@{Set} (Sphere 0) (Sphere 0) := path_universe_uncurried (equiv_susp_neg Empty).
Local Definition flip : U0=U0 := path_sigma_hprop U0 U0 swap.
Local Definition carrier_flip : ap carrier flip=swap := ap_pr1_path_sigma_hprop U0 U0 swap.
Local Definition double_flip {A:Type@{Set}} (h:A=Bool) (p:A=A) :
  ap (fun T:Type@{Set}=>Join (Susp T) (Susp T)) p=1.
Proof. destruct h^. apply PlaneMonodromy.circle_join_action. Defined.
Local Definition action : ap (fun i:U=>pointed_type (E i)) flip=1.
Proof.
  refine (PlaneMonodromy.trivial_loop_via_equiv cover_join flip _).
  refine (ap_compose carrier (fun T:Type@{Set}=>Join (Susp T) (Susp T)) flip @ _).
  apply (double_flip (path_universe_uncurried (pointed_equiv_equiv pequiv_S0_Bool))).
Defined.
(** The projection of the 2-connected cover commutes with transport. *)
Local Definition transport_proj {i j:U} (p:i=j) (z:E i) :
  transport (fun i=>pointed_type (B i)) p z.1 =
    (transport (fun i=>pointed_type (E i)) p z).1.
Proof. destruct p; reflexivity. Defined.
Local Definition tr_susp2 {A A':Type@{Set}} (p:A=A') (x:Susp(Susp A)) :
 transport (fun T=>Susp(Susp T)) p x =
 functor_susp (functor_susp (equiv_path _ _ p)) x.
Proof.
 destruct p. refine ((_ @ functor_susp_idmap x)^).
 apply functor2_susp. apply functor_susp_idmap.
Defined.
Local Definition reflected_cover (z:E U0) : susp_neg (Sphere 1) z.1=z.1.
Proof.
  pose (t:=transport_proj flip z).
  refine (_ @ t @ ap pr1 (_ : transport (fun i=>pointed_type(E i)) flip z=z)).
  2: { refine (transport_compose idmap (fun i=>pointed_type(E i)) flip z @ _).
       exact (transport2 idmap action z). }
  refine (_ @ (transport_compose (fun T=>Susp(Susp T)) carrier flip z.1)^).
  refine (_ @ (tr_susp2 (ap carrier flip) z.1)^).
  rewrite carrier_flip.
  refine ((susp_neg_stable (Sphere 0) z.1)^ @ _).
  refine (functor2_susp (fun y=> (susp_neg_stable Empty y)^) z.1 @ _).
  apply functor2_susp. intro y.
  apply functor2_susp. intro a.
  exact (ap (fun e:Sphere 0 <~> Sphere 0=>e a) (equiv_path_path_universe_uncurried (equiv_susp_neg Empty))^).
Defined.
Local Definition total := psigma ProjectivePlane.complex_hopf.
Local Definition over (z:total) : E U0.
Proof.
  refine (z.1;_).
  refine (@conn_point_elim _ 1 total _ (fun w:total=> @tr 2 (Sphere 2) w.1=tr North) _ 1 z).
  exact (isconnected_equiv' 2 (Sphere 3) ProjectivePlane.complex_total_sphere^-1 (isconnected_sn 1)).
Defined.
Definition eta : psphere 3 ->* psphere 2 :=
  (Build_pMap (A:=total) (B:=psphere 2) pr1 1) o* ProjectivePlane.complex_total_sphere^-1*.
Definition hopf_reflection (x:psphere 3) : susp_neg (Sphere 1) (eta x)=eta x :=
  reflected_cover (over (ProjectivePlane.complex_total_sphere^-1* x)).

(** Each parameter supplies its own map and basepoint path. Pulling back
    through the Hopf projection gives a chosen pointwise square-nullhomotopy. *)
Definition pullback_square {A:Type} {Y:pType}
  (f:A -> psphere 2 -> loops Y) (at_north:forall a, f a North=1)
  (a:A) (x:psphere 3) : f a (eta x) @ f a (eta x)=1.
Proof.
  refine (whiskerL _ (ap (f a) (hopf_reflection x)^) @ _).
  apply (HopfSpinLift.reflected_norm_null _ (f a) (at_north a)).
  exact (ap (f a) (merid (point (psphere 1)))^ @ at_north a).
Defined.
Local Definition unit2 := loop_susp_unit (psphere 2).
(** Reflection of the equator inverts the suspension unit. *)
Local Definition pair_down (x:psphere 3) : unit2 (eta x) @ unit2 (eta x)=1.
Proof.
  exact (pullback_square (fun _:Unit=>unit2) (fun _=>point_eq unit2) tt x).
Defined.
Definition sigma_eta : psphere 4 ->* psphere 3 := @fmap pType pType _ _ psusp _ (psphere 3) (psphere 2) eta.
Local Definition adj := loop_susp_adjoint (psphere 3) (psphere 3) sigma_eta.
Definition adjoint_square (x:psphere 3) : adj x @ adj x=1.
Proof.
  pose (q:=loop_susp_unit_natural eta x).
  exact ((q^ @@ q^) @ pair_down x).
Defined.
Local Definition make_based_null {X Y:pType} (f:X->*Y) (h:forall x,f x=point Y) : f=pconst.
Proof.
  apply path_pforall.
  refine (@Build_pHomotopy X (pfam_const Y) f pconst
    (fun x=>(h x @ (h (@point _ (ispointed_type X)))^) @ point_eq f) _).
  cbn. rewrite concat_pV, concat_1p, concat_p1. reflexivity.
Defined.
Local Definition eval_path {X Y:pType} {f g:X->*Y} (p:f=g) (x:X) :
  ((equiv_path_pforall f g)^-1 p) x=ap (fun m:X->*Y=>m x) p.
Proof. destruct p. reflexivity. Defined.
Local Definition maps := (psphere 3 ->** psphere 3).
Local Definition read := @equiv_loops_ppforall _ (psphere 3) (fun _=>psphere 3).
Local Definition lifted : loops maps := read^-1* adj.
Local Definition at_lift (x:psphere 3) : ap (fun m:maps=>m x) lifted=adj x :=
 (eval_path lifted x)^ @ ap (fun m:psphere 3 ->* loops (psphere 3)=>m x) (eisretr read adj).
Local Definition lifted_square : lifted @ lifted=1.
Proof.
  apply (equiv_inj read). refine (_ @ (point_eq read)^).
  apply make_based_null. intro x.
  exact (eval_path (lifted @ lifted) x @ ap_pp (fun m:maps=>m x) lifted lifted
    @ (at_lift x @@ at_lift x) @ adjoint_square x).
Defined.
Definition suspended_class := pmap_from_psphere_iterated_loops 4 (psphere 3) sigma_eta.
Definition suspended_square : suspended_class @ suspended_class = 1.
Proof.
  pose (c:=pmap_from_psphere_iterated_loops 3 (psphere 3)).
  change (fmap loops c lifted @ fmap loops c lifted=1).
  exact ((fmap_loops_pp c lifted lifted)^ @ ap (fmap loops c) lifted_square @ point_eq (fmap loops c)).
Defined.
Definition homotopy_class : Pi 4 (psphere 3) := tr suspended_class.
Local Open Scope mc_mult_scope.
Definition twice_suspended_hopf : homotopy_class * homotopy_class = 1 :=
  ap tr suspended_square.
End Result.

Section Multiplication.
Context `{Univalence} {Y:pType} (e:psphere@{Set} 3 <~>* loops Y).
Local Notation m := (@hspace_op (psphere@{Set} 3) HopfStage.sphere3_hspace).
Definition middle_difference (a x:psphere@{Set} 3) : loops Y :=
  ((e a)^ @ e (m a x)) @ (e x)^.

Local Definition middle_unit (a:psphere@{Set} 3) : middle_difference a (point (psphere@{Set} 3))=1.
Proof.
  unfold middle_difference.
  rewrite (@hspace_right_identity _ HopfStage.sphere3_hspace a), point_eq.
  rewrite concat_Vp. reflexivity.
Defined.

(** Rotating the two factors in a path product preserves square-nullity. *)
Local Definition rotate_square {V:Type} {v w z:V} (p:v=w) (q:w=z) (r:v=z) :
  (((p^ @ r) @ q^) @ ((p^ @ r) @ q^)=1) ->
  (((p @ q)^ @ r) @ ((p @ q)^ @ r)=1).
Proof. destruct p,q. repeat rewrite concat_1p. repeat rewrite concat_p1. exact idmap. Defined.

Context (D:psphere@{Set} 3 -> psphere@{Set} 2 -> loops Y)
  (factor:forall a x,middle_difference a x = D a (eta x)).
Local Definition D_north (a:psphere@{Set} 3) : D a North=1 :=
  (ap (D a) (point_eq eta))^ @ (factor a (point (psphere@{Set} 3)))^ @ middle_unit a.

Definition middle_difference_square (a x:psphere@{Set} 3) :
  middle_difference a x @ middle_difference a x=1 :=
  (factor a x @@ factor a x) @ pullback_square D D_north a x.

Definition difference_square (a x:psphere@{Set} 3) :
  QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x
    @ QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x=1 :=
  rotate_square (e a) (e x) (e (m a x)) (middle_difference_square a x).
End Multiplication.

(** Evaluation detects the square of a loop in a pointed mapping space.
    The first sphere-loop adjunction reduces to this test on each variable.
    The three remaining maps in the comparison coordinates preserve concatenation. *)
Section Obstruction.
Local Set Universe Minimization ToSet.
Context `{Univalence}.
Local Notation C := QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.curried.
Local Definition loop_square (Y:pType) : loops Y ->* loops Y :=
  Build_pMap (fun p=>p @ p) 1.
Local Definition loop_square_action {Y:pType} (p:loops (loops Y)) :
 fmap loops (loop_square Y) p = p @ p.
Proof.
  change (1 @ (ap (fun q:loops Y=>q @ q) p @ 1)=p @ p).
  refine (concat_1p _ @ concat_p1 _ @ _).
  refine (PlaneMonodromy.ap_binary_family (@concat Y _ _ _) idmap idmap p @ _).
  rewrite (ap_idmap p), ap011_is_ap.
  refine (ap_homotopic_id (@concat_p1 Y _ _) p @@ ap_homotopic_id (@concat_1p Y _ _) p @ _).
  exact ((concat_p1 _ @ concat_1p p) @@ (concat_p1 _ @ concat_1p p)).
Defined.
Local Definition loops_square_null {X Y:pType} (f:X ->* loops Y)
 (sq:forall x, f x @ f x=1) (p:loops X) :
 fmap loops f p @ fmap loops f p=1.
Proof.
 pose (h:=make_based_null (loop_square Y o* f) sq).
 refine ((loop_square_action (fmap loops f p))^ @ _).
 refine ((fmap_comp loops f (loop_square Y) p)^ @ _).
 refine (ap (fun g:X ->* loops Y=> fmap loops g p) h @ _).
 exact (fmap_loops_pconst p).
Defined.
Local Definition detect {X Y:pType} (l:loops (X ->** Y))
 (sq:forall x:X,ap (fun f:X->*Y=>f x) l @ ap (fun f:X->*Y=>f x) l=1) : l @ l=1.
Proof.
 pose (r:=@equiv_loops_ppforall _ X (fun _=>Y)).
 apply (equiv_inj r). refine (_ @ (point_eq r)^). apply make_based_null. intro x.
 exact (eval_path (l @ l) x @ ap_pp (fun f:X->*Y=>f x) l l @ sq x).
Defined.

Local Definition evaluate {X Y:pType} (x:X) : (X ->** Y) ->* Y :=
  Build_pMap (fun f:X->*Y=> f x) 1.
Local Definition evaluate_loop {X Y:pType} (x:X) (p:loops (X ->** Y)) :
  ap (fun f:X->*Y=>f x) p=fmap loops (evaluate x) p.
Proof. exact ((concat_1p _ @ concat_p1 _)^). Defined.
Local Definition preserve_square {X Y:pType} (f:X->*Y) (p:loops X) (h:p@p=1) :
  fmap loops f p @ fmap loops f p=1 :=
  (fmap_loops_pp f p p)^ @ ap (fmap loops f) h @ point_eq (fmap loops f).

Local Definition loops_family_square {X Z Y:pType} (f:Z ->* (X ->** loops Y))
  (h:forall a x, f a x @ f a x=1) (p:loops Z) :
  fmap loops f p @ fmap loops f p=1.
Proof.
  apply detect. intro x.
  pose (el:=@evaluate X (loops Y) x).
  assert (q: ap (fun g:X->*loops Y=>g x) (fmap loops f p) = fmap loops (el o* f) p).
  { refine (@evaluate_loop X (loops Y) x (fmap loops f p) @ _).
    exact ((fmap_comp loops f el p)^). }
  exact ((q @@ q) @ loops_square_null (el o* f) (fun a=>h a x) p).
Defined.

Local Opaque loop_susp_adjoint equiv_loops_ppforall.
Local Definition sphere_step (n:nat) (Z:pType) (f:psphere n.+1 ->* Z) :
 pmap_from_psphere_iterated_loops n.+1 Z f =
   fmap loops (pmap_from_psphere_iterated_loops n Z)
    ((@equiv_loops_ppforall _ (psphere n) (fun _=>Z))^-1*
      (loop_susp_adjoint (psphere n) Z f)).
Proof. reflexivity. Defined.
Universe coordinate_level.
Section Source.
Context {X Y:pType@{coordinate_level}}.
Local Notation M := (X ->** loops Y).
Context (f:psphere@{coordinate_level} 3 ->* M) (sq:forall a x,f a x @ f a x=1).
Local Definition first_adj := loop_susp_adjoint (psphere@{coordinate_level} 2) M f.
Local Definition first_adj_square (z:psphere@{coordinate_level} 2) : first_adj z @ first_adj z=1.
Proof.
  exact (@loops_family_square X (psphere@{coordinate_level} 3) Y f sq (loop_susp_unit (psphere@{coordinate_level} 2) z)).
Defined.
Local Definition read2 := @equiv_loops_ppforall _ (psphere@{coordinate_level} 2) (fun _=>M).
Local Definition lift2 : loops (psphere@{coordinate_level} 2 ->** M) := read2^-1* first_adj.
Local Definition lift2_square : lift2 @ lift2=1.
Proof.
 apply detect. intro z.
 pose (q:=(eval_path lift2 z)^ @
   ap (fun m:psphere@{coordinate_level} 2 ->* loops M=>m z) (eisretr read2 first_adj)).
 exact ((q @@ q) @ first_adj_square z).
Defined.
Local Definition first_coordinate := pmap_from_psphere_iterated_loops 3 M f.
Local Definition coordinate_square : first_coordinate @ first_coordinate=1.
Proof.
 pose (s:=sphere_step 2 M f).
 refine ((s @@ s) @ _).
 exact (preserve_square (pmap_from_psphere_iterated_loops 2 M) lift2 lift2_square).
Defined.
End Source.

Local Opaque pmap_from_psphere_iterated_loops.
Local Notation K := QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.coordinates.
Section FinalCoordinates.
Context {Y:pType@{coordinate_level}} (e:psphere@{coordinate_level} 3 <~>* loops Y).
Context (f:psphere@{coordinate_level} 3 ->* (psphere@{coordinate_level} 3 ->** loops Y))
  (sq:forall a x, f a x @ f a x=1).
Local Definition binary_square : K e f @ K e f=1.
Proof.
  pose (h:=@coordinate_square (psphere@{coordinate_level} 3) Y f sq).
  pose (g:=fmap (iterated_loops 2) (pmap_from_psphere_iterated_loops 3 (loops Y))).
  pose (k:=fmap (iterated_loops 5) e^-1*).
  exact (preserve_square k _ (preserve_square g _ h)).
Defined.
End FinalCoordinates.
Local Opaque QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.curried
 QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.coordinates.
Local Definition raw_obstruction_square {Y:pType@{coordinate_level}} (e:psphere@{coordinate_level} 3 <~>* loops Y) :=
  @binary_square Y e (C e).
Local Strategy expand [QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.obstruction
 QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.curried
 QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.row].
Local Opaque QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference.
Definition obstruction_square {Y:pType@{coordinate_level}}
  (e:psphere@{coordinate_level} 3 <~>* loops Y) :
  (forall a x, QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x
    @ QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x=1) ->
  QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.obstruction e
    @ QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.obstruction e=1.
Proof. exact (raw_obstruction_square e). Defined.
Local Open Scope mc_mult_scope.
Definition twice_difference_class {Y:pType@{coordinate_level}}
  (e:psphere@{coordinate_level} 3 <~>* loops Y)
  (sq:forall a x, QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x
      @ QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference e a x = idpath _) :
  QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference_class e
   * QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.difference_class e=1 :=
  ap tr (obstruction_square e sq).
End Obstruction.
End SuspendedComplexHopf.
