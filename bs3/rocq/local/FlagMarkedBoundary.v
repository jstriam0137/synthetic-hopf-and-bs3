From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** A marked path around the three darts of a flag projects onto the
    ordinary triangle boundary, with its designated parametrization. *)
Module FlagMarkedBoundary.
Section Graph.
Context {V E:Type} (l r:E->V)(M:V->Type)
  (ok:forall e:E,M (l e)->M (r e)->Type).
Local Notation N := (sig M).
Local Notation D := {e:E & {x:M (l e) & {y:M (r e) & ok e x y}}}.
Local Definition src (e:D):N := (l e.1;e.2.1).
Local Definition tgt (e:D):N := (r e.1;e.2.2.1).
Definition graph := Coeq src tgt.
Definition forget : graph->Coeq l r :=
  @Coeq_rec _ _ src tgt _ (fun x=>@coeq _ _ l r x.1) (fun e=>@cglue _ _ l r e.1).
Context (i j k:E)(p:l i=l k)(q:r i=l j)(h:r j=r k).
Definition word : @coeq _ _ l r (l i)=coeq (l i) :=
 cglue i @ ap coeq q @ cglue j @ ap coeq h @ (cglue k)^ @ (ap coeq p)^.
Definition raw := Circle_rec _ _ word.
Context (x:M (l i))(y:M (r i))(z:M (r j))
 (first:ok i x y)(last:ok j (transport M q y) z)
 (long:ok k (transport M p x) (transport M h z)).
Local Definition left:D := (i;(x;(y;first))).
Local Definition right:D := (j;(transport M q y;(z;last))).
Local Definition outer:D := (k;(transport M p x;(transport M h z;long))).
Local Definition over {v v':V}(e:v=v')(t:M v):(v;t)=(v';transport M e t):>N :=
  path_sigma M (v;t) (v';transport M e t) e 1.
Local Definition letter {v v':V}(e:v=v')(t:M v):
  ap forget (ap (@coeq _ _ src tgt) (over e t))=ap (@coeq _ _ l r) e.
Proof. destruct e. reflexivity. Defined.
Local Definition dart (e:D):ap forget (cglue e)=cglue e.1 :=
  @Coeq_rec_beta_cglue _ _ src tgt _ (fun x=>@coeq _ _ l r x.1) (fun e=>@cglue _ _ l r e.1) e.
Definition marked_word:@coeq _ _ src tgt (src left)=coeq (src left) :=
 cglue left @ ap coeq (over q y) @ cglue right @ ap coeq (over h z) @ (cglue outer)^ @ (ap coeq (over p x))^.
Definition word_agreement : ap forget marked_word=word.
Proof. unfold marked_word,word. rewrite !ap_pp, !ap_V, (dart left), (dart right), (dart outer), !letter. reflexivity. Defined.
Definition boundary := Circle_rec _ _ marked_word.
Definition boundary_agreement : forget o boundary == raw.
Proof.
  snapply Circle_ind; [reflexivity|].
  refine (@transport_paths_FlFr _ _ (forget o boundary) raw _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  refine (ap_compose boundary forget loop @ ap (ap forget) (Circle_rec_beta_loop _ _ marked_word) @ _).
  exact (word_agreement @ (Circle_rec_beta_loop _ _ word)^).
Defined.
End Graph.
End FlagMarkedBoundary.
