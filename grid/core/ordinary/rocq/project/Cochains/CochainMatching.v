(** Contractible choices for extending a functional relation across a cell. *)
From HoTT Require Import Basics Types.
Local Open Scope path_scope.

Definition transport_two {A B} (R:A -> B -> Type)
  {a a':A} {b b':B} (p:a=a') (q:b=b') : R a b -> R a' b' :=
  match p,q with idpath,idpath => idmap end.

Local Definition exchange_fields {T} (P Q : T -> Type)
  (D : forall t, P t -> Q t -> Type) :
  {z : {t:T & Q t} & {p : P z.1 & D z.1 p z.2}} <~>
  {z : {t:T & P t} & {q : Q z.1 & D z.1 z.2 q}}.
Proof.
  snapply equiv_adjointify.
  1,2: intro z; exact ((z.1.1; z.2.1); (z.1.2; z.2.2)).
  all: reflexivity.
Defined.

Definition assemble_functional {T} (P Q : T -> Type)
  (D : forall t, P t -> Q t -> Type) (base : Contr {t:T & Q t})
  (field : forall t q, Contr {p : P t & D t p q})
  : Contr {z : {t:T & P t} & {q : Q z.1 & D z.1 z.2 q}}.
Proof.
  exact (@contr_equiv' _ _ (exchange_fields P Q D)
    (@istrunc_sigma _ _ _ base (fun z => field z.1 z.2))).
Defined.

Local Definition second_transport {C E} (d : C -> E -> Type) {x e e'}
  (v : d x e) (q : e = e') : transport_two d idpath q v = transport (d x) q v.
Proof. destruct q; reflexivity. Defined.

Definition cell_functional {A B C E}
  (R : A -> B -> Type) (d : C -> E -> Type) {a : A} {x x' : C}
  (p : x = x') {e : E} (v : d x e)
  (c : B -> E) (lift : forall b, R a b -> d x' (c b))
  (singleton : Contr {b : B & R a b}) (boundary : Contr {y : E & d x' y})
  : Contr {f : {b:B & e = c b} & {w : R a f.1 &
           transport_two d p f.2 v = lift f.1 w}}.
Proof.
  destruct p.
  refine (assemble_functional (fun b => e = c b) (R a)
    (fun b q w => transport_two d idpath q v = lift b w) singleton _).
  intros b w.
  refine (@contr_equiv' _ _ _ (@contr_paths_contr {y : E & d x y} boundary
    (e;v) (c b; lift b w))).
  refine (_ oE (equiv_path_sigma (d x) (e;v) (c b; lift b w))^-1%equiv).
  apply equiv_functor_sigma_id. intro q. exact (equiv_concat_l (second_transport d v q) _).
Defined.

