From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Spaces Require Import Finite.Fin Finite.Finite.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import Z AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup.
Require Import TripleSheetRetraction CyclicMarkedFrames MarkedFrameOrders MarkedCarrierUniverses CircleGroupGenerator.
Require SmallFrameTruncation SmallMarkedOrders.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module FlagSecondRestriction.
Module N := MarkedFrameOrders.MarkedFrameOrders.
Module C := N.C.
Module W := N.W.
Module R := W.R.
Local Opaque R.rotation_group W.sphere W.reflection.
Section Reduction.
Context `{Univalence} {A B:Type}(f:A->B)(c:IsConnMap (Tr 1) f)(b1:IsTrunc 1 B)(x:A).
Local Notation K := (@LoopGroup [B,f x] b1).
Local Definition path_connected:IsConnMap (Tr 0) (@ap _ _ f x x) :=
  @isconnmap_ap_isconnmap _ 0 _ _ f c x x.
Local Definition pi_fun : Pi1 [A,x] -> K := @Trunc_rec 0 (x=x) (f x=f x)
  (@istrunc_paths B 0 b1 _ _) (ap f).
Local Definition pi_map : GroupHomomorphism (Pi1 [A,x]) K.
Proof.
  apply (Build_GroupHomomorphism pi_fun). intros p q. strip_truncations. exact (ap_pp f p q).
Defined.
Local Definition pi_equiv : Pi1 [A,x] <~> K := Build_Equiv _ _ pi_fun
  (@isequiv_O_rec_conn_map (Tr 0) _ _ (@istrunc_paths B 0 b1 _ _) (ap f) path_connected).
End Reduction.

Section GroupoidCover.
Context `{Univalence} {D:Type}(Q:D->Type)(dc:IsConnected (Tr 0) D)
  (ec:IsConnected (Tr 0) (sig Q))(dt:IsTrunc 1 D)(qt:forall d, IsHSet (Q d)).
Local Notation et := (TripleSheetRetraction.TripleSheetRetraction.total_trunc Q dt qt).
Local Definition covering_retract (b:sig Q)(sheets:merely(Q b.1<~>Fin 3))
  (size:merely((b=b)<~>Fin 4))(gen:merely {h:GroupHomomorphism abgroup_Z (@LoopGroup [sig Q,b] et) & forall g,merely(hfiber h g)}):
  merely {r:D->sig Q & r o pr1==idmap}.
Proof.
  destruct b as [d k]. simple refine (Trunc_rec _ gen). intros [h full].
  exact (TripleSheetRetraction.TripleSheetRetraction.retraction Q d k dc ec dt qt sheets size h full).
Defined.
Local Definition from_space {A:Type}(f:A->sig Q)(c:IsConnMap (Tr 1) f)(x:A)
  (sheets:merely(Q (f x).1<~>Fin 3))(size:merely(Pi1 [A,x]<~>Fin 4))(gen:cyclic_loop_presentation A x):
  merely {r:D->sig Q & r o pr1==idmap}.
Proof.
  pose (p:=pi_equiv f c et x). pose (hom:=pi_map f et x).
  simple refine (covering_retract (f x) sheets (Trunc_functor (-1) (fun e=>e oE p^-1) size) _).
  refine (Trunc_functor (-1) _ gen). intros [h full]. exists (grp_homo_compose hom h).
  intro y. refine (Trunc_functor (-1) _ (full (p^-1 y))). intros [n a]. exact (n;ap p a @ eisretr p y).
Defined.
End GroupoidCover.

Section Geometry.
Context `{Univalence}.
Local Notation diag := N.M.diagonals.
Local Notation axes := R.axes.
Local Notation F := flag_circle_frames.
Local Definition one (t:R.base) := Tr 1 (F t).
Local Definition simple (t:R.base) : IsConnected (Tr 0) (one t) :=
  @isconnected_trunc (F t) 0 1 (N.O.fiber_connected t).
Local Definition BG := {m:sig diag & one m.1}.
Local Definition sides (s:BG) := axes s.1.1.
Local Definition sides_set (s:BG):IsHSet(sides s) := _.
Local Definition E := sig sides.
Local Definition base_trunc:IsTrunc 1 BG.
Proof. unfold BG. snapply istrunc_sigma.
  1: snapply istrunc_sigma; [exact (TorsorCoordinates.torsors_one_type R.rotation_group)| intro t; exact _].
  intro m;exact _. Defined.
Local Definition total_trunc:IsTrunc 1 E.
Proof. unfold E. snapply istrunc_sigma. 1: exact base_trunc. intros [[t d] p];exact _. Defined.
Local Definition base_conn:IsConnected (Tr 0) BG :=
  @isconnected_sigma (Tr 0) _ _ C.diagonal_base_connected (fun m=>simple m.1).
Local Definition rearranged := {m:sig C.both & one m.1}.
Local Definition reorder:rearranged<~>E.
Proof.
  snapply equiv_adjointify.
  - intros [[t [i d]] s]. exact (((t;d);s);i).
  - intros [[[t d] s] i]. exact (((t;(i,d));s)).
  - intros [[[t d] s] i]. reflexivity.
  - intros [[t [i d]] s]. reflexivity.
Defined.
Local Definition total_conn:IsConnected (Tr 0) E := @isconnected_equiv' (Tr 0) _ _ reorder
  (@isconnected_sigma (Tr 0) _ _ C.flag_base_connected (fun b=>simple b.1)).
Local Definition unmark : flag_circle_space <~> {m:sig C.both & F m.1} :=
  (interchange_mark F C.both)^-1%equiv.
Local Definition truncate_flag : {m:sig C.both & F m.1}->rearranged :=
  functor_sigma idmap (fun m:sig C.both=>@tr 1 (F m.1)).
Local Definition classify_flag:flag_circle_space->E := reorder o (truncate_flag o unmark).
Local Opaque reorder unmark.
Local Definition flag_cover:IsConnMap (Tr 1) classify_flag.
Proof.
  exact (@conn_map_compose (Tr 1) _ _ _ (truncate_flag o unmark) reorder
    (@conn_map_compose (Tr 1) _ _ _ unmark truncate_flag (@conn_map_isequiv (Tr 1) _ _ unmark _)
      (@conn_map_functor_sigma (Tr 1) _ _ _ _ idmap (fun m:sig C.both=>@tr 1 (F m.1))
        (fun m=>conn_map_to_O (O:=Tr 1) _) (@conn_map_isequiv (Tr 1) _ _ idmap _)))
    (@conn_map_isequiv (Tr 1) _ _ reorder _)).
Defined.
Local Transparent reorder unmark.

Definition retract_spin : merely {r:BG->E & r o pr1 ==idmap}.
Proof.
  pose (m:=C.flag0). pose proof (@merely_isconnected (-1) _ (N.O.fiber_connected m.1)) as w.
  simple refine (Trunc_rec _ w). intro v.
  pose (j:=((m.1;v);m.2):flag_circle_space).
  exact (from_space sides base_conn total_conn base_trunc sides_set classify_flag flag_cover j
    (N.axes3 (classify_flag j).1.1.1) (SmallMarkedOrders.SmallMarkedOrders.flag_order j)
    (CyclicMarkedFrames.CyclicMarkedFrames.flagged_cyclic j)).
Defined.
Local Definition extend_on_groupoid (Z:Type)(hz:IsTrunc 2 Z)(f:flag_circle_space->Z) : E->Z.
Proof.
  intros [[[t d] s] i].
  pose (h:=SmallFrameTruncation.SmallFrameTruncation.one_truncation t i d).
  exact (@Trunc_rec 2 (F t) Z hz (fun w=>f((t;w);(i,d))) (@Trunc_rec 1 (F t) (Tr 2 (F t)) h tr s)).
Defined.
Definition extends (Z:Type)(hz:IsTrunc 2 Z)(f:flag_circle_space->Z) :
  merely {d:W.M.diagonal_frames F->Z & forall j,d(W.M.flag_diagonal F j)=f j}.
Proof.
  refine (Trunc_functor (-1) _ retract_spin). intros [r sect].
  pose (extend:=extend_on_groupoid Z hz f).
  exists (fun w:W.M.diagonal_frames F=>extend(r((w.1.1;w.2);tr w.1.2))).
  intros [[t w] [i d]]. exact (ap extend (sect (classify_flag ((t;w);(i,d))))).
Defined.
End Geometry.
End FlagSecondRestriction.
