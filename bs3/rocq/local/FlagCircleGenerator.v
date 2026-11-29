From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import Join Suspension HomotopyGroup.
From HoTT.Spaces Require Import Circle.
Require Import SpinAxis ProjectivePlane PlaneCofiber UniversalAxis PolarLoopLifting PoleFrameLoops.
Require FlagPolarComparison FlagFrameIsotopy SignedFlagTorsor.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Definition sign_classifier_equivalence `{Univalence}{A:Type}(f:A->two_point_sets)
  (c:Contr {x:A & (f x).1}):IsEquiv f.
Proof. apply isequiv_contr_map. intro T.
  pose proof (Trunc_functor (-1) (path_sigma_hprop T two_point_origin) T.2) as p.
  strip_truncations. rewrite p.
  exact (@contr_equiv' _ _ (equiv_functor_sigma_id (fun a=>signed_labels_fiber (f a))) c).
Defined.
Module FlagCircleGenerator.
Module S:=SignedFlagTorsor.SignedFlagTorsor.
Module P:=FlagPolarComparison.FlagPolarComparison.
Module W:=P.W.
Module C:=S.C.
Section Flags.
Context `{Univalence}.
Definition marks:=sig C.both.
Definition labels (m:marks):two_point_sets:=P.sign_pair m.1 (fst m.2).
Definition classifier:marks <~> two_point_sets :=
  Build_Equiv _ _ labels (sign_classifier_equivalence labels
    (@contr_equiv' _ _ S.signs_over_flags^-1%equiv S.signed_flags_contractible)).
Local Definition E (t:two_point_sets):=Join t.1 t.1.
Definition equator_orbit:{m:marks & E (labels m)} <~> Circle :=
  PlaneCofiber.read_equiv oE PlaneCofiber.collapse_line oE equiv_functor_sigma_pb (Q:=E) classifier.
Local Definition V (m:marks):=FlagFrameIsotopy.flag_normal_sphere (labels m).
Local Definition anti (m:marks):=FlagFrameIsotopy.common_normal_antipode (labels m).
Local Definition pole (m:marks):V m:=joinl true.
Local Definition fiber (m:marks):=axis_direction (anti m).
Local Definition at_pole (m:marks):E (labels m)<~>fiber m (pole m).
Proof.
  pose (t:=labels m). pose (q:=Trunc_functor_equiv 2 (equiv_join_susp (E t))).
  refine ((equiv_ap' q (tr (joinl true)) (tr (joinl false)))^-1%equiv oE _).
  exact (axis_equator_at_pole (E t) (UniversalAxis.polar_square_circle t)).
Defined.
Local Definition along (m:marks):W.frames_at m.1 <~> sig (fiber m) :=
  P.normal_frame_equivalence m.1 (fst m.2) (snd m.2).
Local Definition connected (m:marks):IsConnected (Tr 1) (V m) :=
  @isconnected_equiv' (Tr 1) _ _ (P.signed_normal_sphere m.1 (fst m.2) (snd m.2)) (W.sphere_connected m.1).
Definition framed:={m:marks & W.frames_at m.1}.
Definition map_from_circle:Circle->framed :=
  (equiv_functor_sigma_id (fun m=>(along m)^-1%equiv)) o include_pole_frames V pole fiber o
  (equiv_functor_sigma_id at_pole oE equator_orbit^-1).
Definition map_connected:IsConnMap (Tr 0) map_from_circle.
Proof. unfold map_from_circle. apply conn_map_compose.
  - apply conn_map_compose.
    + intro t. apply isconnected_contr. exact _.
    + exact (pole_inclusion_connected V pole fiber connected).
  - intro t. apply isconnected_contr. exact _.
Defined.
Definition generates (z:Circle):forall g,merely(hfiber (WindingPushout.group_action_on_paths map_from_circle z) g).
Proof. simple refine (Trunc_ind _ _). intro p.
 pose (s:=@isconnmap_ap_isconnmap _ (-1) _ _ map_from_circle map_connected z z).
 refine (Trunc_functor (-1) _ (@center _ (s p))). intros [q h]. exact (tr q;ap tr h).
Defined.
End Flags.
End FlagCircleGenerator.
