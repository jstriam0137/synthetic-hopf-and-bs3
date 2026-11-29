From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
Require TorusClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module MatchingCocycles.
Section Matching.
Context `{Funext} {A B E T:Type}(l:E->A)(r:E->B)(a:A->T)(b:B->T)
 (eqv:forall e,a(l e)=b(r e))(Z:pType).
Local Notation X:=(loops Z).
Local Notation V:=(Pushout l r).
Local Definition projection:V->T:=Pushout_rec T a b eqv.
Definition comparison (k:V->X)(h:T->X)
 (left:forall x,k(pushl x)=h(a x))(right:forall x,k(pushr x)=h(b x))
 (extend:forall t:E->loops X,merely {s:B->loops X & forall e,s(r e)=t e}):
 merely(k=h o projection).
Proof.
 pose (edge:=fun e=>ap k (pglue e)).
 pose (target:=fun e=>ap h (eqv e)).
 pose (defect:=fun e=>(right(r e))^ @ (edge e)^ @ left(l e) @ target e).
 pose (coord:=TorusClass.TorusClass.loop_at_loop Z).
 pose proof(extend (fun e=>coord (h(b(r e))) (defect e))) as g. strip_truncations. destruct g as [s ok].
 pose (endloop:=fun v=>(coord(h(b v)))^-1 (s v)).
 assert (edgeok:forall e,endloop(r e)=defect e).
 { intro e. exact(ap ((coord _)^-1) (ok e) @ eissect (coord _) _). }
 apply tr,path_forall. refine(Pushout_ind (fun x=>k x=(h o projection)x) left (fun v=>right v @ endloop v) _).
 intro e. rewrite (transport_paths_FlFr (f:=k)(g:=h o projection)(pglue e) (left(l e))).
 rewrite (ap_compose projection h (pglue e)). unfold projection. rewrite (Pushout_rec_beta_pglue (f:=l)(g:=r) T a b eqv e).
 change ((edge e)^ @ left(l e) @ target e = right(r e) @ endloop(r e)).
 rewrite edgeok. unfold defect. rewrite !concat_pp_p. rewrite concat_p_Vp. reflexivity.
Defined.
End Matching.
End MatchingCocycles.
