From HoTT Require Import Basics Types Pointed Truncations Cubical.DPath Cubical.PathSquare.
From HoTT.Homotopy Require Import HSpaceS1 Suspension.
From HoTT.Spaces Require Import Spheres.
Require HopfStage CDSquareDifference CDLongitudeSign.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDSignedFiller.
Module D:=CDSquareDifference.CDSquareDifference.
Module G:=CDLongitudeSign.CDLongitudeSign.
Local Notation C:=(Sphere@{Set} 1).
Local Notation B:=(Sphere@{Set} 2).
Local Notation generator:=(merid (@North Empty) @ (merid (@South Empty))^).
Definition winding {X:Type} {pt0:X} (d:C->X)(b:d North=pt0):pt0=pt0 :=
  b^ @ ap d generator @ b.
Local Definition change_base {X:Type}{pt0 x y:X}(comm:forall a b:pt0=pt0,a@b=b@a)
  (i:x=pt0)(j:y=pt0)(p:x=y)(r:x=x)(s:y=y)(h:r@p=p@s):
  i^@r@i=j^@s@j.
Proof.
  destruct i,j. rewrite !concat_1p,!concat_p1.
  apply (cancelL p). exact (comm p r @ h).
Defined.
Local Definition through {X Y}{x a:X}{b:Y}(g:X->Y)(i:x=a)(k:g a=b)(r:x=x):
  (ap g i @ k)^ @ ap g r @ (ap g i @ k) = k^ @ ap g (i^ @ r @ i) @ k.
Proof. destruct i,k. hott_simpl. Defined.
Definition homotopic {X:Type}{z:X}{d e:C->D.loop2 z}(b:d North=1)(c:e North=1)(h:d==e):
  winding d b=winding e c :=
  change_base eckmann_hilton b c (h North) _ _ (concat_Ap h generator).

Local Definition diagonal {I X Y:Type}(f:I->X->Y)(d:I->X)
  {s t:I}(p:s=t):
  ap (fun i=>f i (d i)) p =
  ap (fun i=>f i (d s)) p @ ap (f t) (ap d p).
Proof. destruct p. reflexivity. Defined.
Local Definition null_action {I X:Type}{b:X}(f:I->X)(h:forall i,f i=b)
  {i:I}(p:i=i):ap f p=1.
Proof.
  apply (cancelR _ _ (h i)).
  refine (concat_Ap h p @ whiskerL (h i) (ap_const p b) @ concat_p1 _ @ (concat_1p _)^).
Defined.
(** A varying based map acts on a loop in a family through its value at
    the basepoint. In particular, phase-dependent changes of basepoint
    make no additional term in the relative winding. *)
Definition varying {X Y:Type}{a:X}{b:Y}(f:C->X->Y)(u:forall i,f i a=b)
  (d:C->X)(i:d North=a) :
  winding (fun s=>f s (d s)) (ap (f North) i @ u North)=
  (u North)^ @ ap (f North) (winding d i) @ u North.
Proof.
  unfold winding. refine (whiskerR (whiskerL _ (diagonal f d generator @
    whiskerR (null_action (fun s=>f s (d North)) (fun s=>ap (f s) i @ u s) generator) _
    @ concat_1p _)) _ @ _).
  apply through.
Defined.
Local Definition uncenter {X}{x y:X}(b:x=y)(r:x=x)(h:b^ @ r @ b=1):r=1.
Proof. destruct b. exact ((concat_1p r)^ @ (concat_p1 _)^ @ h). Defined.
Local Definition inv_base {X:Type}{z:X}(x:D.loop2 z){r:x=1}:
  x^=1 := ap inverse r.
Definition inverted {X:Type}{z:X}(d:C->D.loop2 z)(b:d North=1):
  winding (fun s=>(d s)^) (ap inverse b)=(winding d b)^.
Proof.
  refine (_ @ D.inverse_action (winding d b)).
  unfold winding.
  rewrite (ap_compose d inverse generator).
  symmetry. refine (ap_pp inverse (b^ @ ap d generator) b @ _).
  apply (fun p=>whiskerR p (ap inverse b)).
  exact (ap_pp inverse b^ (ap d generator) @ whiskerR (ap_V inverse b) _).
Defined.
Definition zero_null `{Univalence} {X:Type}{pt0:X}(d:C->X)(b:d North=pt0)
  (h:tr (winding d b)=tr 1 :> Tr 0 _):merely (forall s,d s=pt0).
Proof.
  pose proof ((equiv_path_Tr (n:=-1) _ _)^-1 h) as k. strip_truncations.
  apply tr. refine (Sph1_ind (fun s=>d s=pt0) b _).
  apply dp_paths_Fl. rewrite (uncenter b (ap d generator) k). apply concat_1p.
Defined.

Local Definition move_unit {X} {x y:X}(p:x=y):transport (@D.loop2 X) p 1=1.
Proof. destruct p. reflexivity. Defined.
Local Definition move_wind {X} {x y:X}(p:x=y)(w:G.loop3 x):
  (move_unit p)^ @ ap (transport (@D.loop2 X) p) w @ move_unit p =
  transport (@G.loop3 X) p w.
Proof. destruct p. cbn. rewrite concat_1p,concat_p1. apply ap_idmap. Defined.
Definition action {X Y}(f:X->Y){x:X}{y:Y}(p:f x=y)(u:D.loop2 x):D.loop2 y :=
  transport (@D.loop2 Y) p (ap (ap f) u).
Local Definition action_path {X Y}(f:C->X->Y){x:X}{y:Y}
  (p:forall s,f s x=y)(d:C->D.loop2 x)(b:d North=1) :=
  ap (action (f North) (p North)) b @ move_unit (p North).
Definition action_winding {X Y}(f:C->X->Y){x:X}{y:Y}(p:forall s,f s x=y)
  (d:C->D.loop2 x)(b:d North=1):
  winding (fun s=>action (f s) (p s) (d s)) (action_path f p d b)=
  transport (@G.loop3 Y) (p North) (G.map3 (f North) (winding d b)).
Proof.
  refine (@varying (D.loop2 x) (D.loop2 y) 1 1
    (fun s=>action (f s) (p s)) (fun s=>move_unit (p s)) d b @ _).
  unfold action.
  refine (whiskerR (whiskerL _ (ap_compose (@ap _ _ (@ap _ _ (f North) x x) 1 1)
    (transport (@D.loop2 Y) (p North)) (winding d b))) _ @ move_wind _ _).
Defined.

Section Cancellation.
Context `{Univalence}.
Variable x:B.
Variables (p:forall s:C,G.first x=x) (q:forall s:C,G.second x=x).
Variable d:C->D.loop2 x.
Variable base:d North=1.
Let l (s:C):=action G.first (p s) (d s).
Let r (s:C):=action G.second (q s) (d s).
Let bl:l North=1:=action_path (fun _=>G.first) p d base.
Let br:r North=1:=action_path (fun _=>G.second) q d base.
Let class:=tr (winding d base):Tr 0 _.

(** The marked-corner comparison needed for cancellation can vary
    over the phase. No compatibility of its chosen basepoint values is
    required. *)
Definition signed_compatibility := forall s:C,
  (l s)^=action G.second (q s) (d (HopfStage.complex_neg s)).
Definition null_from_signed (h:signed_compatibility):merely (forall s,d s=1).
Proof.
  assert (hl:tr (winding l bl)=class) by exact
    (ap tr (action_winding (fun _=>G.first) p d base) @ G.first_on_pi3 x (p North) (winding d base)).
  assert (hr:tr (winding r br)=class) by exact
    (ap tr (action_winding (fun _=>G.second) q d base) @ G.second_on_pi3 x (q North) (winding d base)).
  pose (move:=fun s=>h s @ ap (action G.second (q s) o d) (HopfStage.complex_neg_id s)).
  pose (compare:=homotopic br (ap inverse bl) (fun s=>(move s)^) @ inverted l bl).
  apply (zero_null d base),G.sphere2_inverse_fixed.
  exact (hr^ @ ap tr compare @ ap (Trunc_functor 0 inverse) hl).
Defined.
End Cancellation.

Local Definition chart_unit {X}{x y z t:X}{p:x=y}{q:z=t}{r:x=z}{s:y=t}
  (w:PathSquare p q r s):D.relative w w=1.
Proof.
  destruct p,q. change (D.slide r ((sq_1G^-1 w) @ (sq_1G^-1 w)^)=1).
  refine (ap (D.slide r) (concat_pV _) @ _). destruct r. reflexivity.
Defined.
Definition longitude (s:C):=
  PathSquare (@merid C North) (@merid C South)^ (merid s) (merid (susp_neg (Sphere 0) s))^.
Definition longitude_unique `{Univalence} (w e:forall s:C,longitude s)
  (at_north:w North=e North) (p:forall s:C,G.first (@North C)=North)
  (q:forall s:C,G.second (@North C)=North)
  (signed:signed_compatibility North p q (fun s=>D.relative (w s) (e s))):
  merely (w=e).
Proof.
  pose (base:=ap (D.relative (w North)) at_north^ @ chart_unit (w North)).
  refine (Trunc_functor (-1) _ (null_from_signed North p q _ base signed)).
  intro h. apply path_forall. intro s.
  exact (equiv_inj (D.relative (w s)) (chart_unit (w s) @ (h s)^)).
Defined.
End CDSignedFiller.
