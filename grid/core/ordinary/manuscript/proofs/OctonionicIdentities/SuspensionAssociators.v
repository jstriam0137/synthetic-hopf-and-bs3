(** The associator of an H-space on a suspension becomes trivial when
    its first and last arguments agree. The proof keeps the corner of the
    two unit homotopies when extending over a wedge. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.Suspension Homotopy.Wedge.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Local Lemma seam_algebra {X : Type} {a b c d e : X}
  (p : a = b) (q : b = c) (r : d = c) (s : e = d)
  : (p @ q @ r^) @ s^ = p @ (s @ r @ q^)^.
Proof. destruct p, q, r, s; reflexivity. Qed.

Local Lemma unit_corner {X : Type} (f g : X -> X)
  (l : forall y, f y = y) (r : forall y, g y = y) (y : X)
  : ap g (l y) @ (l (g y))^ = r (f y) @ (ap f (r y))^.
Proof.
  rewrite (ap_homotopic_id r (l y)), (ap_homotopic_id l (r y)).
  apply seam_algebra.
Qed.

Section Wedge.
  Context (X : pType) (m : X -> X -> X).
  Context (L : forall y, m (point X) y = y) (R : forall y, m y (point X) = y).
  Context (y : X).
  Let first (t : X * X) := m (m (fst t) y) (snd t).
  Let last (t : X * X) := m (fst t) (m y (snd t)).

  Definition outside_associator : forall w : Wedge X X,
    first (wedge_incl X X w) = last (wedge_incl X X w).
  Proof.
    apply (@wedge_ind_FlFr X X X (first o wedge_incl X X) (last o wedge_incl X X)
      (fun x => R (m x y) @ (ap (m x) (R y))^)
      (fun z => ap (fun b => m b z) (L y) @ (L (m y z))^)).
    rewrite (ap_compose (wedge_incl X X) first),
            (ap_compose (wedge_incl X X) last), wedge_incl_beta_wglue.
    cbn. rewrite concat_1p, concat_p1.
    exact (unit_corner (m (point X)) (fun b => m b (point X)) L R y).
  Defined.
  Local Lemma ap_unit_self (f : X -> X) (h : forall z, f z = z) (z : X)
    : ap f (h z) = h (f z).
  Proof. refine (ap_homotopic_id h (h z) @ _). apply concat_pp_V. Qed.

  Context (c : L (point X) = R (point X)).
  Let first_pair (t : X * X) := m (m (fst t) (snd t)) y.
  Let last_pair (t : X * X) := m (fst t) (m (snd t) y).

  Definition initial_associator : forall w : Wedge X X,
    first_pair (wedge_incl X X w) = last_pair (wedge_incl X X w).
  Proof.
    apply (@wedge_ind_FlFr X X X (first_pair o wedge_incl X X) (last_pair o wedge_incl X X)
      (fun x => ap (fun b => m b y) (R x) @ (ap (m x) (L y))^)
      (fun z => ap (fun b => m b y) (L z) @ (L (m z y))^)).
    rewrite (ap_compose (wedge_incl X X) first_pair),
            (ap_compose (wedge_incl X X) last_pair), wedge_incl_beta_wglue.
    cbn. rewrite concat_1p, concat_p1.
    rewrite (ap_unit_self (m (point X)) L y), c. reflexivity.
  Defined.
End Wedge.

Section Suspension.
  Context (Y : pType).
  Let X := psusp Y.
  Context (m : X -> X -> X).
  Context (L : forall y, m (point X) y = y) (R : forall y, m y (point X) = y).

  Definition suspension_diagonal (P : X * X -> Type)
    (w : forall z : Wedge X X, P (wedge_incl X X z)) (x : X) : P (x,x).
  Proof.
    pose (z := psusp_pinch Y x).
    refine (@transport _ P _ (x,x) _ (w z)).
    apply path_prod.
    - exact (wedge_pr1_psusp_pinch x).
    - exact (wedge_pr2_psusp_pinch x).
  Defined.

  Definition suspension_flexibility (x y : X) : m (m x y) x = m x (m y x)
    := suspension_diagonal (fun t => m (m (fst t) y) (snd t) = m (fst t) (m y (snd t)))
         (outside_associator X m L R y) x.

  Context (c : L (point X) = R (point X)).
  Definition suspension_left_alternative (x y : X) : m (m x x) y = m x (m x y)
    := suspension_diagonal (fun t => m (m (fst t) (snd t)) y = m (fst t) (m (snd t) y))
         (initial_associator X m L R y c) x.
End Suspension.
