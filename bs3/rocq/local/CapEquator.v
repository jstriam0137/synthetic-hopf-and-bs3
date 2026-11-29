From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import GraphQuotient Coeq.
Require Import FlagCells SignedFlags FanCollapse Hemisphere.
Require ColoredCaps.
Local Open Scope path_scope.
Module CapEquator.
Module C:=ColoredCaps.ColoredCaps.
Section Charts.
Context `{Univalence}{S I:Type}{L:I->Type} `{IsHSet S}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet (flag_vertex P)) (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e))).
Local Definition U:=equator_nodes lab.
Local Definition arc (u v:U):= {e:flag_edge P & ((flag_src P e=u.1)*(flag_tgt P e=v.1))%type}.
Local Definition into_color (v:flag_vertex P) (x:cap_label S) (p:lab v=x):
 colored lab v=Hemisphere.color_at lab v x p.
Proof. destruct p;reflexivity. Defined.
Local Definition color_node (u:U):colored lab u.1=inr u:=into_color u.1 _ u.2.
Local Definition node_inj {v:flag_vertex P}{u:U}(q:colored lab v=inr u):v=u.1.
Proof.
 assert (h:lab v=inr tt) by exact ((Hemisphere.part_colored lab v)^ @ ap (Hemisphere.part lab) q).
 pose (p:=(into_color v _ h)^ @ q).
 exact (ap (fun k:S+U=>match k with inl _=>u.1|inr z=>z.1 end) p).
Defined.
Local Definition from_raw {v:flag_vertex P}{u:U}(p:v=u.1):colored lab v=inr u:=
 ap (colored lab) p @ color_node u.
Local Definition arcs1 (u v:U):incidence lab u v <~> arc u v.
Proof.
 snapply equiv_adjointify.
 - intros [e [p q]]. exact (e;(node_inj p,node_inj q)).
 - intros [e [p q]]. exact (e;(from_raw p,from_raw q)).
 - intros [e h]. apply path_sigma_hprop. reflexivity.
 - intros [e h]. apply path_sigma_hprop. reflexivity.
Defined.
Local Definition R (u v:U):=
 {e:C.zero (C.elab P lab) & ((C.vl P lab e=u)*(C.vr P lab edge e=v))%type}.
Local Definition arcs2 (u v:U):R u v<~>arc u v.
Proof.
 snapply equiv_adjointify.
 - intros [[e h] [p q]]. exact (e; (ap pr1 p,ap pr1 q)).
 - intros [e [p q]]. assert (z:C.elab P lab e=inr tt).
   { unfold C.elab. rewrite p,q,u.2,v.2. reflexivity. }
   exists (e;z). split; apply path_sigma_hprop;assumption.
 - intros [e [p q]]. apply path_sigma_hprop. reflexivity.
 - intros [[e h] [p q]]. apply path_sigma_hprop, path_sigma_hprop. reflexivity.
Defined.
Definition equator_equiv : C.equator P lab edge <~> equator_graph lab.
Proof.
 change (GraphQuotient R <~> GraphQuotient (incidence lab)).
 apply equiv_path. apply (ap (@GraphQuotient U)).
 apply path_forall. intro u. apply path_forall. intro v.
 exact (path_universe_uncurried ((arcs1 u v)^-1 oE arcs2 u v)).
Defined.
End Charts.
End CapEquator.
