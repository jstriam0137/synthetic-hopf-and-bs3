From HoTT Require Import Basics Types Pointed.
From HoTT.Classes.interfaces Require Import abstract_algebra.
From HoTT.Homotopy Require Import CayleyDickson HSpace HSpaceS1 Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require HopfStage.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerAction.
Local Notation C := (Sphere 1).
Local Notation J := (Join C C).
Local Notation bar := HopfStage.complex_conj.
Local Notation neg := HopfStage.complex_neg.
Local Notation mu := sgop_s1.
Local Notation diag := functor_join.

(** Maps between joins which interchange the two summands. *)
Definition reverse {A B U V:Type} (f:A->V) (g:B->U) : Join A B -> Join U V :=
  Join_rec (joinr o f) (joinl o g) (fun a b=>(jglue (g b) (f a))^).
Local Definition edge {A B U V:Type} (f:A->V) (g:B->U) (a:A)(b:B) :
  ap (reverse f g) (jglue a b)=(jglue (g b) (f a))^ :=
  Join_rec_beta_jglue _ _ _ a b.

Local Definition flipped_naturality {U V:Type}{u u':U}{v v':V}(p:u=u')(q:v=v'):
  (jglue u v)^ @ ap joinl p=ap joinr q @ (jglue u' v')^.
Proof. destruct p,q. exact (concat_p1 _ @ (concat_1p _)^). Defined.
Local Definition reroute {A B U V:Type} {f f':A->V} {g g':B->U}
  (p:f==f') (q:g==g') : reverse f g==reverse f' g'.
Proof.
  snapply Join_ind_FlFr.
  - exact (fun a=>ap joinr (p a)).
  - exact (fun b=>ap joinl (q b)).
  - intros a b. rewrite !edge. apply flipped_naturality.
Defined.

Local Definition reverse_diag {A B U V P Q:Type}
  (f:A->U)(g:B->V)(h:U->Q)(k:V->P):
  reverse h k o diag f g == reverse (h o f) (k o g).
Proof.
  snapply Join_ind_FlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  rewrite ap_compose, functor_join_beta_jglue. rewrite !edge. reflexivity.
Defined.
Local Definition diag_reverse {A B U V P Q:Type}
  (f:A->V)(g:B->U)(h:U->P)(k:V->Q):
  diag h k o reverse f g == reverse (k o f) (h o g).
Proof.
  snapply Join_ind_FlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  rewrite ap_compose, edge, ap_V, functor_join_beta_jglue, edge. reflexivity.
Defined.
Local Definition reverse_both {A B U V P Q:Type}
  (f:A->V)(g:B->U)(h:U->Q)(k:V->P):
  reverse h k o reverse f g == diag (k o f) (h o g).
Proof.
  snapply Join_ind_FlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  rewrite ap_compose, edge, ap_V, edge, inv_V, functor_join_beta_jglue. reflexivity.
Defined.

Section Action.
Context `{Univalence}.
Local Notation m := (@hspace_op (pjoin (psphere 1) (psphere 1)) HopfStage.join_circle_hspace).
Local Notation j := (@joinr C C North).
Definition weyl := reverse (fun x=>bar x) (fun y=>neg (bar y)).
Local Definition bare := reverse (fun x=>bar x) (fun y=>bar y).
Local Definition weyl_bare : weyl == bare :=
  reroute (fun _=>1) (fun y=>HopfStage.complex_neg_id (bar y)).
Definition weyl_is_right_j (x:J) : m x j=weyl x.
Proof.
  change (reverse (fun c=>mu (bar c) North) (fun d=>mu (neg North) (bar d)) x=weyl x).
  refine (reroute (fun c=>rightidentity_s1 _) (fun d=>_) x).
  exact (ap (fun t=>mu t (bar d)) (HopfStage.complex_neg_id North) @ leftidentity_s1 _ @
    (HopfStage.complex_neg_id (bar d))^).
Defined.

Local Definition conjconj (x:C) : bar (bar x)=x :=
  @involutive_conjugate_susp (Sphere 0) _ (susp_neg_inv Empty) x.
Local Definition conjprod (a b:C):bar (mu a b)=mu (bar a) (bar b) :=
  HopfStage.complex_conj_distr a b @ commutative_sgop_s1 _ _.
Local Definition real_commutes (a:C)(x:J):bare (m (joinl a) x)=m (joinl a) (bare x).
Proof.
  refine (reverse_diag (mu a) (mu (bar a)) bar bar x @ _).
  refine (reroute (fun c=>conjprod a c) (fun d=>_) x @ (diag_reverse bar bar (mu a) (mu (bar a)) x)^).
  exact (conjprod (bar a) d @ ap (fun p=>mu p (bar d)) (conjconj a)).
Defined.
Local Definition imaginary_commutes (b:C)(x:J):bare (m (joinr b) x)=m (joinr b) (bare x).
Proof.
  pose (f:=fun c:C=>mu c b). pose (g:=fun d:C=>mu (neg d) (bar b)).
  refine (reverse_both f g bar bar x @ _ @ (reverse_both bar bar f g x)^).
  apply functor2_join.
  - intro c. refine (conjprod c b @ _).
    exact (ap (fun t=>mu t (bar b)) (HopfStage.complex_neg_id (bar c))^).
  - intro d.
    refine (ap bar (ap (fun t=>mu t (bar b)) (HopfStage.complex_neg_id d)) @ conjprod d (bar b) @ _).
    exact (ap (mu (bar d)) (conjconj b)).
Defined.

Definition real_wall (a:C)(x:J):weyl (m (joinl a) x)=m (joinl a) (weyl x) :=
  weyl_bare _ @ real_commutes a x @ (ap (m (joinl a)) (weyl_bare x))^.
Definition imaginary_wall (b:C)(x:J):weyl (m (joinr b) x)=m (joinr b) (weyl x) :=
  weyl_bare _ @ imaginary_commutes b x @ (ap (m (joinr b)) (weyl_bare x))^.

(** The Weyl element conjugates the full right circle action on the sphere. *)
Definition circle_conjugation (c:C)(x:J):weyl (m x (joinl c))=m (weyl x) (joinl (bar c)).
Proof.
  refine (weyl_bare _ @ reverse_diag (fun t=>mu t c) (mu c) bar bar x @ _).
  refine (reroute (fun t=>_) (fun t=>_) x @
    (diag_reverse bar bar (fun t=>mu t (bar c)) (mu (bar c)) x)^ @ _).
  - exact (conjprod t c @ commutative_sgop_s1 _ _).
  - exact (conjprod c t @ commutative_sgop_s1 _ _).
  - exact (ap (fun y=>m y (joinl (bar c))) (weyl_bare x)^).
Defined.

(** The square is the specific central half-turn in the circle. *)
Definition weyl_square (x:J):weyl (weyl x)=m x (joinl (neg North)).
Proof.
  refine (reverse_both bar (fun d=>neg (bar d)) bar (fun d=>neg (bar d)) x @ _).
  apply functor2_join.
  - intro c. refine (ap neg (conjconj c) @ (ap neg (rightidentity_s1 c))^ @ _).
    exact (@cdi_susp_factorneg_r _ HopfStage.real_imaginaroid c North)^.
  - intro d.
    refine ((@swapop_conjugate_susp _ HopfStage.real_neg (bar d)) @ ap neg (conjconj d) @
      (ap neg (leftidentity_s1 d))^ @ _).
    exact (@cdi_negate_susp_factornegleft _ HopfStage.real_imaginaroid North d)^.
Defined.

(** To paste the displayed walls it suffices to compare the two naturality
    paths on every first-input join edge. The second argument is still the
    full join in this formulation. *)
Definition wall (a:J) := forall x:J, weyl (m a x)=m a (weyl x).
Definition paste_walls
  (mixed:forall a b:C, transport wall (jglue a b) (real_wall a)=imaginary_wall b) :
  forall a:J, wall a := Join_ind wall real_wall imaginary_wall mixed.
End Action.
End CDNormalizerAction.
