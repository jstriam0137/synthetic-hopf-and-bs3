(** Path decoding from a functional relation. Naturality is proved in its
    contractible total space, without identifying arbitrary path witnesses. *)
From HoTT Require Import Basics Types Homotopy.IdentitySystems.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition decode_relation {A : Type} (R : A -> A -> Type)
  (functional : forall a, Contr {b : A & R a b}) {a b : A}
  (refl_a : R a a) (r : R a b) : a = b :=
  ap pr1 (@path_contr _ (functional a) (a;refl_a) (b;r)).

Definition decode_relation_reflexivity {A : Type} (R : A -> A -> Type)
  (functional : forall a, Contr {b : A & R a b}) (a : A) (r : R a a)
  : decode_relation R functional r r = 1.
Proof.
  unfold decode_relation.
  change (ap pr1 (@path_contr _ (functional a) (a;r) (a;r)) = ap pr1 (idpath (a;r))).
  apply (ap (fun q => ap pr1 q)).
  exact (@path_contr _ (@contr_paths_contr _ (functional a) (a;r) (a;r)) _ _).
Defined.

Definition first_projection_natural {A B : Type} {P : A -> Type} {Q : B -> Type}
  (f : A -> B) (g : forall a, P a -> Q (f a)) {u v : sig P} (p : u = v)
  : ap f (ap pr1 p) = ap pr1 (ap (functor_sigma f g) p).
Proof. destruct p. reflexivity. Defined.

Definition decode_relation_natural {A B : Type} (f : A -> B)
  (R : A -> A -> Type) (S : B -> B -> Type)
  (functionalR : forall a, Contr {b : A & R a b})
  (functionalS : forall a, Contr {b : B & S a b})
  (map : forall a b, R a b -> S (f a) (f b)) {a b : A} (refl_a : R a a) (r : R a b)
  : ap f (decode_relation R functionalR refl_a r) =
    decode_relation S functionalS (map a a refl_a) (map a b r).
Proof.
  unfold decode_relation.
  refine (@first_projection_natural A B (R a) (S (f a)) f (map a)
    (a;refl_a) (b;r) (@path_contr _ (functionalR a) (a;refl_a) (b;r)) @ _). apply ap.
  exact (@path_contr _ (@contr_paths_contr _ (functionalS (f a)) _ _) _ _).
Defined.

Definition relation_path_equivalence {A : Type} (R : A -> A -> Type)
  (functional : forall a, Contr {b : A & R a b})
  (reflexive : forall a, R a a) (a b : A) : R a b <~> (a = b) :=
  equiv_path_from_contr a (R a) (reflexive a) (functional a) b.

