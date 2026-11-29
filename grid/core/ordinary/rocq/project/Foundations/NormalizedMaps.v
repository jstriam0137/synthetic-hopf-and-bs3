(** Complete normalization paths are retained. Only an equivalence of
    the input with the constants makes this space contractible. *)
From HoTT Require Import Basics Types HFiber.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition NormalizedMap {X S B : Type} (unit : X -> S) (constant : X -> B) :=
  {f : S -> B & forall x, constant x = f (unit x)}.

Definition NormalizedSection {X S : Type} (unit : X -> S) (B : S -> Type)
  (constant : forall x, B (unit x)) :=
  {f : forall s, B s & forall x, constant x = f (unit x)}.

Definition normalized_sections_contractible `{Funext} {X S : Type} (unit : X <~> S)
  (B : S -> Type) (constant : forall x, B (unit x))
  : Contr (NormalizedSection unit B constant).
Proof.
  pose (pre := @equiv_functor_forall _ S B X (fun x => B (unit x)) unit _
    (fun _ => idmap) (fun _ => isequiv_idmap _)).
  refine (contr_equiv' (hfiber pre constant) _).
  refine (equiv_functor_sigma_id (fun f => _)).
  exact (equiv_apD10 (fun x => B (unit x)) constant (fun x => f (unit x))
    oE equiv_path_inverse _ _).
Defined.

Definition normalized_maps_contractible `{Funext} {X S B : Type}
  (unit : X <~> S) (constant : X -> B) : Contr (NormalizedMap unit constant)
  := normalized_sections_contractible unit (fun _ => B) constant.

Definition compose_normalized {X S T B : Type} (unit : X -> S)
  (middle : X -> T) (constant : X -> B)
  (f : NormalizedMap unit middle) (g : NormalizedMap middle constant)
  : NormalizedMap unit constant :=
  (g.1 o f.1; fun x => g.2 x @ ap g.1 (f.2 x)).

Definition precompose_normalized {X S T B : Type} (unit : X -> S)
  (middle : X -> T) (constant : X -> B) (r : S -> T)
  (keep : forall x, r (unit x) = middle x) (f : NormalizedMap middle constant)
  : NormalizedMap unit constant :=
  (f.1 o r; fun x => f.2 x @ (ap f.1 (keep x))^).

Definition compare_normalized `{Funext} {X S B : Type}
  (unit : X <~> S) (constant : X -> B)
  (f g : NormalizedMap unit constant) : f = g :=
  @path_contr _ (normalized_maps_contractible unit constant) f g.

