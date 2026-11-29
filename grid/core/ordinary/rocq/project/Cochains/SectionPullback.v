(** Pullback descent for dependent records and dependent products. *)
From HoTT Require Import Basics Types HFiber Limits.Pullback.
Local Open Scope path_scope.

Section TotalSquare.
  Context {A L R B : Type} (al : A -> L) (ar : A -> R)
    (lb : L -> B) (rb : R -> B) (base_square : lb o al == rb o ar).
  Context (E : A -> Type) (EL : L -> Type) (ER : R -> Type) (EB : B -> Type).
  Context (el : forall a, E a -> EL (al a)) (er : forall a, E a -> ER (ar a))
    (bl : forall l, EL l -> EB (lb l)) (br : forall r, ER r -> EB (rb r)).

  Definition matched_data (q : Pullback lb rb) :=
    { x : EL q.1 & { y : ER q.2.1 &
       transport EB q.2.2 (bl _ x) = br _ y }}.

  Local Definition unpack_match : { q : Pullback lb rb & matched_data q }
    <~> Pullback (functor_sigma lb bl) (functor_sigma rb br).
  Proof.
    refine (equiv_functor_sigma_id (fun u =>
      equiv_functor_sigma_id (fun v =>
        equiv_path_sigma EB (functor_sigma lb bl u) (functor_sigma rb br v))) oE _).
    unfold matched_data, Pullback.
    snapply equiv_adjointify.
    - intros [[l [r p]] [x [y m]]]. exact ((l;x); (r;y); (p;m)).
    - intros [[l x] [[r y] [p m]]]. exact ((l;r;p);x;y;m).
    - intros [[l x] [[r y] [p m]]]. reflexivity.
    - intros [[l [r p]] [x [y m]]]. reflexivity.
  Defined.

  Context (square : forall a x,
    transport EB (base_square a) (bl _ (el a x)) = br _ (er a x)).

  Definition fiber_match (a : A) (x : E a) : matched_data (pullback_corec base_square a)
    := (el a x; er a x; square a x).

  Definition total_square (z : sig E)
    : functor_sigma lb bl (functor_sigma al el z) =
      functor_sigma rb br (functor_sigma ar er z)
    := path_sigma' EB (base_square z.1) (square z.1 z.2).

  Definition section_total_pullback (pb : IsPullback base_square)
    (fib : forall a, IsEquiv (fiber_match a)) : IsPullback total_square.
  Proof.
    unfold IsPullback.
    pose (combine := equiv_functor_sigma' (equiv_ispullback base_square pb)
                       (fun a => Build_Equiv _ _ _ (fib a))).
    exact (equiv_isequiv (unpack_match oE combine)).
  Defined.
End TotalSquare.

Section PointwiseSquare.
  Context `{Funext} {P : Type} {A L R B : P -> Type}
    (al : forall p, A p -> L p) (ar : forall p, A p -> R p)
    (lb : forall p, L p -> B p) (rb : forall p, R p -> B p).

  Local Definition pointwise_pb :
    Pullback (fun s p => lb p (s p)) (fun s p => rb p (s p))
    <~> (forall p, Pullback (lb p) (rb p)).
  Proof.
    refine (equiv_sig_coind L (fun p x => {y : R p & lb p x = rb p y}) oE _).
    apply equiv_functor_sigma_id. intro l.
    refine (equiv_sig_coind R (fun p y => lb p (l p) = rb p y) oE _).
    exact (equiv_functor_sigma_id (fun r => equiv_apD10 B _ _)).
  Defined.

  Definition section_forall_pullback
    (h : forall p a, lb p (al p a) = rb p (ar p a))
    (pb : forall p, IsPullback (h p))
    (k : forall (s : forall p, A p),
       (fun p => lb p (al p (s p))) = (fun p => rb p (ar p (s p))))
    (ok : forall s p, h p (s p) = apD10 (k s) p)
    : IsPullback (f:=fun s p => al p (s p)) (h:=fun s p => ar p (s p))
       (k:=fun s p => lb p (s p)) (g:=fun s p => rb p (s p)) k.
  Proof.
    unfold IsPullback. refine (@cancelL_isequiv _ _ _ pointwise_pb _ _ _).
    refine (isequiv_homotopic (equiv_functor_forall_id
                                 (fun p => equiv_ispullback (h p) (pb p))) _).
    intro s. apply path_forall. intro p.
    exact (path_sigma' _ 1 (path_sigma' _ 1 (ok s p))).
  Defined.
End PointwiseSquare.

(** Parallel equivalences on the two vertical sides give a pullback
    square, regardless of the horizontal maps. *)
Definition pullback_along_equivalences {A L R B : Type}
  {al : A -> L} {ar : A -> R} {lb : L -> B} {rb : R -> B}
  (h : lb o al == rb o ar) (ea : IsEquiv al) (eb : IsEquiv rb)
  : IsPullback h.
Proof.
  refine (@cancelL_isequiv _ _ _ (@pullback_pr1 _ _ _ lb rb)
            (pullback_corec h) _ ea).
  refine (@isequiv_pr1_contr _ _ _). intro l.
  refine (contr_equiv' (hfiber rb (lb l)) _).
  exact (equiv_functor_sigma_id (fun r => equiv_path_inverse _ _)).
Defined.

