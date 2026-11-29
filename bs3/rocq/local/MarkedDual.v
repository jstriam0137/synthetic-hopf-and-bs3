From HoTT Require Import Basics Types Truncations.
Require Import FlagCells.
Require ChamberDual ChamberSigns.
Local Open Scope path_scope.
Module MarkedDual.
Module D:=ChamberDual.ChamberDual.
Section Families.
Context {I:Type}(P:I->FlagPresentation)(pos:forall i,flag_triangle(P i)->Bool).
Definition face:={i:I & flag_triangle(P i)}.
Definition edge:={i:I & flag_edge(P i)}.
Definition side(d:face)(k:D.slot):edge:=(d.1;D.side_at (P d.1) d.2 k).
Definition positive(d:face):=pos d.1 d.2.
Definition lift_pair i u v (p:D.pair (D.side_at(P i)) (pos i) u v):
 D.pair side positive (i;u) (i;v).
Proof.
 snapply D.Build_pair.
 - exact (i;D.shared p).
 - exact (D.position p).
 - exact (D.positive_opposite p).
 - exact (ap (fun e:flag_edge(P i)=>(i;e):edge) (D.left_hit p)).
 - exact (ap (fun e:flag_edge(P i)=>(i;e):edge) (D.right_hit p)).
 - intros [j f] k h. pose (a:=(equiv_path_sigma _ _ _)^-1 h^). clearbody a. clear h.
   destruct a as [r s]. cbn in r,s. destruct r. destruct (D.all_hits p f k s^) as [[m|m] t];split.
   + left. exact (ap (fun z:flag_triangle(P i)=>(i;z):face) m).
   + exact t.
   + right. exact (ap (fun z:flag_triangle(P i)=>(i;z):face) m).
   + exact t.
Defined.
Definition lift_walk i u v (p:@D.walk _ _ (D.side_at(P i)) (pos i) u v):@D.walk _ _ side positive (i;u) (i;v).
Proof. induction p as [|a b e k ih];[exact D.stay|exact (D.next (lift_pair _ _ _ e) ih)]. Defined.
Definition connected `{Univalence} (ci:IsConnected (Tr 0) I)(cp:forall i,D.connected (P i) (pos i)):
 forall f g,merely (@D.walk _ _ side positive f g).
Proof.
 intros [i u] [j v]. pose proof (@merely_path_is0connected _ I ci i j) as p.
 revert v. strip_truncations. destruct p. intro v. apply (Trunc_functor _ (lift_walk i u v)), cp.
Defined.
End Families.
End MarkedDual.
