(** Evaluation at a unique top cell and removal of vacuous fields, with
    ordinary membership types and explicit homotopical proof irrelevance. *)
From HoTT Require Import Basics Types HFiber Spaces.Nat.Core.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section UniqueField.
  Context `{Funext} {Cell : Type} (rank : Cell -> nat) (member : Cell -> Type)
    {member_hprop : forall q, IsHProp (member q)}
    (p : Cell) (k : nat) (rk : rank p = k) (here : member p)
    (unique : forall q, rank q = k -> member q -> q = p).
  Local Existing Instance member_hprop.

  Local Definition top_index := {q : Cell & (rank q = k) * member q}.
  Local Instance top_index_contr : Contr top_index.
  Proof.
    refine (Build_Contr _ (p; (rk,here)) _).
    intros [q [r h]]. apply path_sigma_hprop. exact (unique q r h)^.
  Defined.

  Definition top_eval (F : forall q, rank q = k -> member q -> Type)
    : (forall q r u, F q r u) <~> F p rk here.
  Proof.
    set (D := fun j : top_index => F j.1 (fst j.2) (snd j.2)).
    refine (equiv_contr_forall D oE _).
    refine (@equiv_adjointify (forall q r u, F q r u) (forall j : top_index, D j)
      (fun s j => s j.1 (fst j.2) (snd j.2))
      (fun t q r u => t (q; (r,u))) _ _).
    - intro t. apply path_forall. intros [q [r u]]. reflexivity.
    - intro s. reflexivity.
  Defined.

  Context {B D X : Type} (res : B -> D) `{IsEquiv B D res} (constant : X -> D)
    (F : forall (s : B) (q : Cell), rank q = k -> member q -> Type)
    (field_equiv : forall s, F s p rk here <~> {x : X & res s = constant x}).

  Definition principal_top : {s : B & forall q r u, F s q r u} <~> X.
  Proof.
    refine (equiv_sigma_contr (fun x => hfiber res (constant x)) oE
      equiv_sigma_symm (fun s x => res s = constant x) oE _).
    apply equiv_functor_sigma_id. intro s.
    exact (field_equiv s oE top_eval (F s)).
  Defined.
End UniqueField.

Definition vacant_fields `{Funext} {Cell : Type}
  (R member : Cell -> Type)
  (absent : forall q, R q -> member q -> Empty)
  (F : forall q, R q -> member q -> Type)
  : Contr (forall q r h, F q r h).
Proof.
  refine (Build_Contr _ (fun q r h => Empty_rec (absent q r h)) _).
  intro z. apply path_forall. intro q. apply path_forall. intro r.
  apply path_forall. intro h. exact (Empty_rec (absent q r h)).
Defined.

Definition forget_fields `{Funext} {U V : Type}
  {HU : IsHProp U} {HV : IsHProp V} (j : V -> U) (dv : Decidable V)
  (F : U -> Type) (unused : forall u, (V -> Empty) -> Contr (F u))
  : IsEquiv (fun (s : forall u, F u) v => s (j v)).
Proof.
  destruct dv as [v|no].
  - exact (equiv_isequiv (equiv_functor_forall_pb
      (@equiv_iff_hprop V HV U HU j (fun _ => v)))).
  - refine (isequiv_adjointify _ (fun s u => @center _ (unused u no)) _ _).
    + intro s. apply path_forall. intro v. exact (Empty_rec (no v)).
    + intro s. apply path_forall. intro u. exact (@contr _ (unused u no) (s u)).
Defined.


