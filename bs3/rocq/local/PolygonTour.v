From HoTT Require Import Basics Types Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle Int.
Local Open Scope path_scope.

(** A map from a circle to a circle that admits a left inverse is an
    equivalence. The image of one dart under a collapse to the circle can
    therefore detect whether a proposed perimeter traverses a polygon once. *)
Local Definition exp_negative {X:Type} {x:X} (p:x=x) (k:Int) :
  loopexp p (-k)%int=(loopexp p k)^.
Proof.
  induction k as [|k|k].
  - reflexivity.
  - rewrite int_neg_succ, loopexp_pred_l, loopexp_succ_r, inv_pp, IHk. reflexivity.
  - rewrite int_neg_pred, loopexp_succ_l, loopexp_pred_r, inv_pp, inv_V, IHk. reflexivity.
Defined.
Local Definition exp_product {X:Type} {x:X} (p:x=x) (m n:Int) :
  loopexp (loopexp p n) m=loopexp p (m*n)%int.
Proof.
  induction m as [|m|m].
  - reflexivity.
  - rewrite int_mul_succ_l, loopexp_add, loopexp_succ_l, IHm. reflexivity.
  - rewrite int_mul_pred_l, loopexp_add, loopexp_pred_l, IHm, (exp_negative p n). reflexivity.
Defined.
Local Definition circle_eta {Y:Type} (f:Circle->Y) :
  f == Circle_rec Y (f base) (ap f loop).
Proof.
  snapply Circle_ind. 1: reflexivity.
  rewrite (transport_paths_FlFr (f:=f) (g:=Circle_rec Y (f base) (ap f loop)) loop),
    concat_p1, Circle_rec_beta_loop, concat_Vp. reflexivity.
Defined.
Local Definition power_map (n:Int) := Circle_rec Circle base (loopexp loop n).
Local Definition normal_rec `{Univalence} (y:Circle) (p:y=y) (k:y=base) :
  {n:Int & Circle_rec Circle y p=power_map n}.
Proof.
  destruct k^. exists (Circle_encode base p).
  apply (ap (Circle_rec Circle base)).
  exact (equiv_inj equiv_loopCircle_int (Circle_encode_loopexp (Circle_encode base p))^).
Defined.
Local Definition normalize `{Univalence} (f:Circle->Circle) :
  merely {n:Int & f=power_map n}.
Proof.
  simple refine (Trunc_rec _ (merely_path_is0connected Circle (f base) base)).
  intro k. destruct (normal_rec (f base) (ap f loop) k) as [n e].
  apply tr. exists n. exact (path_forall _ _ (circle_eta f) @ e).
Defined.
Local Definition powers_commute (m n:Int) : power_map m o power_map n == power_map n o power_map m.
Proof.
  snapply Circle_ind. 1: reflexivity.
  rewrite (transport_paths_FlFr (f:=power_map m o power_map n) (g:=power_map n o power_map m) loop), concat_p1.
  apply moveR_Vp. rewrite concat_p1. symmetry.
  rewrite (ap_compose (power_map n) (power_map m) loop), (ap_compose (power_map m) (power_map n) loop).
  unfold power_map. rewrite !Circle_rec_beta_loop, !ap_loopexp, !Circle_rec_beta_loop, !exp_product.
  apply ap. apply int_mul_comm.
Defined.
Definition circle_split_equiv `{Univalence} {C:Type} (circle:merely (Circle=C :> Type))
    (f:Circle->C) (r:C->Circle) (section:r o f == idmap) : IsEquiv f.
Proof.
  strip_truncations. destruct circle.
  pose proof (normalize f) as nf. pose proof (normalize r) as nr. strip_truncations.
  destruct nf as [m fm], nr as [n rn]. destruct fm^, rn^.
  exact (isequiv_adjointify _ _ (fun z => powers_commute m n z @ section z) section).
Defined.

Definition circle_tour_by_collapse `{Univalence} {C:Type} (circle:merely (Circle=C :> Type))
    (y:C) (p:y=y) (r:C->Circle) (k:r y=base)
    (once: ap r p @ k=k @ loop) : IsEquiv (Circle_rec C y p).
Proof.
  refine (circle_split_equiv circle (Circle_rec C y p) r _). snapply Circle_ind.
  - exact k.
  - rewrite (transport_paths_FlFr (f:=r o Circle_rec C y p) (g:=idmap) loop), ap_idmap.
    rewrite concat_pp_p. apply moveR_Vp. rewrite (ap_compose (Circle_rec C y p) r loop), Circle_rec_beta_loop. exact once^.
Defined.
