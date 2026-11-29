From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy.HSpace Require Import Core.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module DeloopedCoherence.

(** The associator points from the right bracketing to the left bracketing,
    as in [concat_p_pp]. All the displayed equations are identity types. *)
Record Laws (X:pType) (m:X->X->X) := {
  unit_left : forall x, m (point X) x = x;
  unit_right : forall x, m x (point X) = x;
  reciprocal : X -> X;
  inverse_left : forall x, m (reciprocal x) x = point X;
  inverse_right : forall x, m x (reciprocal x) = point X;
  associator : forall x y z, m x (m y z) = m (m x y) z;
  pentagonator : forall w x y z,
    (ap (m w) (associator x y z) @ associator w (m x y) z)
      @ ap (fun a => m a z) (associator w x y)
    = associator w x (m y z) @ associator (m w x) y z;
  triangulator : forall x y,
    associator x (point X) y @ ap (fun a => m a y) (unit_right x)
    = ap (m x) (unit_left y)
}.
Arguments associator {_ _} _ _ _ _.
Arguments pentagonator {_ _} _ _ _ _ _.
Arguments triangulator {_ _} _ _ _.

(** The endpoints vary here, so ordinary path induction simultaneously
    normalizes a whole composable chain. *)
Definition path_pentagon {Y:Type}{u v w x y:Y}
  (p:u=v)(q:v=w)(r:w=x)(s:x=y) :
  (ap (fun t=>p @ t) (concat_p_pp q r s) @ concat_p_pp p (q@r) s)
      @ ap (fun t=>t @ s) (concat_p_pp p q r)
  = concat_p_pp p q (r@s) @ concat_p_pp (p@q) r s.
Proof. destruct p,q,r,s. reflexivity. Defined.

Definition path_triangle {Y:Type}{u v w:Y}(p:u=v)(q:v=w) :
  concat_p_pp p 1 q @ ap (fun t=>t@q) (concat_p1 p)
  = ap (fun t=>p@t) (concat_1p q).
Proof. destruct p,q. reflexivity. Defined.

Definition loop_laws (B:pType) : Laws (loops B) (fun p q=>p@q) :=
  Build_Laws (loops B) _ (fun p=>concat_1p p) (fun p=>concat_p1 p)
    (fun p=>p^) (fun p=>concat_Vp p) (fun p=>concat_pV p)
    (fun p q r=>concat_p_pp p q r) (fun p q r s=>path_pentagon p q r s)
    (fun p q=>path_triangle p q).

Definition multiply {B X:pType}(e:X <~>* loops B)(x y:X) : X :=
  e^-1 (e x @ e y).
Definition preserves {B X:pType}(e:X <~>* loops B)(x y:X) :
  e (multiply e x y) = e x @ e y := eisretr e _.

Definition pull_laws `{Univalence} {B X:pType} (e:X <~>* loops B) :
  Laws X (multiply e).
Proof.
  revert e. apply (equiv_ind (Build_Equiv _ _ (@pequiv_path X (loops B)) _)).
  exact (paths_ind_r (loops B) (fun Y p=>Laws Y (multiply (pequiv_path p))) (loop_laws B) X).
Defined.

Definition hspace `{Univalence} {B X:pType} (e:X <~>* loops B) : IsHSpace X :=
  Build_IsHSpace X (multiply e) (unit_left _ _ (pull_laws e)) (unit_right _ _ (pull_laws e)).
Definition associative `{Univalence} {B X:pType} (e:X <~>* loops B) :
  Associative (multiply e) := associator (pull_laws e).

(** A boundary in any iterated identity type can be filled by evaluating
    on the all-identity chain, provided it is formulated for arbitrary
    composable paths. This is the path-induction rule behind the higher
    associativity coherences. No restriction on the dimension of the
    boundary or on the length of the chain is needed. *)
Fixpoint Chain {B:Type}(n:nat)(x:B) : Type :=
  match n with
  | O => Unit
  | S k => {y:B & (x=y) * Chain k y}%type
  end.
Fixpoint identity_chain {B:Type}(n:nat)(x:B) : Chain n x :=
  match n with O=>tt | S k=>(x;(1,identity_chain k x)) end.
Definition chain_contraction {B:Type}(n:nat) :
  forall (x:B)(v:Chain n x), identity_chain n x = v.
Proof.
  induction n as [|n ih].
  - intros x []. reflexivity.
  - intros x [y [p rest]]. destruct p.
    exact (ap (fun t=>(x;(1,t))) (ih x rest)).
Defined.
Definition extend_coherence {B:Type}{n:nat}{x:B} (boundary:Chain n x -> Type)
  (at_identity:boundary (identity_chain n x)) (c:Chain n x) : boundary c :=
  transport boundary (chain_contraction n x c) at_identity.

Definition extend_coherence_identity {B:Type}{n:nat}{x:B}
  (P:Chain n x -> Type)(v:P (identity_chain n x)) :
  extend_coherence P v (identity_chain n x) = v.
Proof.
  assert (c: Contr (Chain n x)) by exact
    (Build_Contr _ (identity_chain n x) (chain_contraction n x)).
  apply (transport2 P (q:=1)). apply path_contr.
Defined.

Fixpoint Tuple (X:Type)(n:nat) : Type :=
  match n with O=>Unit | S k=>(X * Tuple X k)%type end.
Fixpoint as_loop_chain {B X:pType}(e:X <~>* loops B)(n:nat) :
  Tuple X n -> Chain n (point B) :=
  match n with
  | O => fun _=>tt
  | S k => fun v=>(point B;(e (fst v), as_loop_chain e k (snd v)))
  end.
Definition higher {B X:pType}(e:X <~>* loops B){n:nat}
  (boundary:Chain n (point B) -> Type)(at_identity:boundary (identity_chain n (point B)))
  (v:Tuple X n) : boundary (as_loop_chain e n v) :=
  extend_coherence boundary at_identity (as_loop_chain e n v).

End DeloopedCoherence.
