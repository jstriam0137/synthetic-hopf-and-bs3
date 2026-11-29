(** Ordinary dependent field descent, including change of a bottom edge
    by a specified homotopy. No judgmental proof-irrelevance is used. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.SectionPullback Cochains.SectionExcision.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition path_forall3_1 `{Funext} {A : Type} {B : A -> Type}
  {C : forall a, B a -> Type} {D : forall a b, C a b -> Type}
  (f : forall a b c, D a b c)
  : path_forall f f (fun a => path_forall _ _ (fun b =>
      path_forall _ _ (fun c => idpath (f a b c)))) = 1.
Proof.
  refine (ap (path_forall f f) _ @ path_forall_1 f).
  apply path_forall. intro a.
  refine (ap (path_forall _ _) _ @ path_forall_1 _).
  apply path_forall. intro b. apply path_forall_1.
Defined.

Definition pullback_change_left
  {A L R B : Type} {f : A -> L} {h : A -> R} {k k' : L -> B} {g : R -> B}
  (hk : k == k') (square : k o f == g o h) (square' : k' o f == g o h)
  (compat : forall a, square a = hk (f a) @ square' a)
  (pb : IsPullback square') : IsPullback square.
Proof.
  pose (E := equiv_functor_sigma_id (fun l =>
    equiv_functor_sigma_id (fun r => equiv_concat_l (hk l) (g r)))).
  unfold IsPullback in *.
  refine (@isequiv_homotopic _ _ (E o pullback_corec square') _ _ _).
  - intro a. exact (path_sigma' _ 1 (path_sigma' _ 1 (compat a)^)).
Defined.

Section Fields.
  Context `{Funext} {P : Type} (rank_witness : P -> Type)
    (U L R I : P -> Type)
    {propU : forall p, IsHProp (U p)} {propL : forall p, IsHProp (L p)}
    {propR : forall p, IsHProp (R p)} {propI : forall p, IsHProp (I p)}.
  Local Existing Instances propU propL propR propI.
  Context (lu : forall p, L p -> U p) (ru : forall p, R p -> U p)
    (il : forall p, I p -> L p) (ir : forall p, I p -> R p)
    (both : forall p, L p -> R p -> I p)
    (neither : forall p, (L p -> Empty) -> (R p -> Empty) -> U p -> Empty)
    (square : forall p i, lu p (il p i) = ru p (ir p i))
    (dl : forall p, Decidable (L p)) (dr : forall p, Decidable (R p))
    (T : forall p, rank_witness p -> U p -> Type).

  Definition fields_left (s : forall p k u, T p k u) p k l := s p k (lu p l).
  Definition fields_right (s : forall p k u, T p k u) p k r := s p k (ru p r).
  Definition fields_bottom_left (s : forall p k l, T p k (lu p l)) p k i
    := transport (T p k) (square p i) (s p k (il p i)).
  Definition fields_bottom_right (s : forall p k r, T p k (ru p r)) p k i
    := s p k (ir p i).
  Definition fields_square (s : forall p k u, T p k u)
    : fields_bottom_left (fields_left s) =
      fields_bottom_right (fields_right s)
    := path_forall _ _ (fun p => path_forall _ _ (fun k =>
        path_forall _ _ (fun i => apD (s p k) (square p i)))).

  Definition fields_pullback : IsPullback fields_square.
  Proof.
    refine (section_forall_pullback
      (fun p s k l => s k (lu p l)) (fun p s k r => s k (ru p r))
      (fun p s k i => transport (T p k) (square p i) (s k (il p i)))
      (fun p s k i => s k (ir p i))
      (fun p s => path_forall _ _ (fun k =>
        path_forall _ _ (fun i => apD (s k) (square p i)))) _
      fields_square _).
    - intro p.
      refine (section_forall_pullback
        (fun k s l => s (lu p l)) (fun k s r => s (ru p r))
        (fun k s i => transport (T p k) (square p i) (s (il p i)))
        (fun k s i => s (ir p i))
        (fun k s => path_forall _ _ (fun i => apD s (square p i))) _ _ _).
      + intro k. exact (incidence_pullback (lu p) (ru p) (il p) (ir p)
          (both p) (neither p) (square p) (T p k) (dl p) (dr p)).
      + intros s k. exact (apD10_path_forall _ _ _ k)^.
    - intros s p. exact (apD10_path_forall _ _ _ p)^.
  Defined.
End Fields.

