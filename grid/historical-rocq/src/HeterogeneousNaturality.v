(** Maps of three-input pairings act on the actual raw clutching projections.
    The comparison need only commute up to a specified homotopy. *)
From HoTT Require Import Basics Types Tactics HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Suspension.
From OctonionicHopf Require Import AlternateHeterogeneousHopf824 HeterogeneousProjection.
Local Open Scope path_scope.
Set Universe Polymorphism.

Section HeterogeneousNaturality.
Context {A B C A' B' C' : Type} (m : A -> B -> C) (n : A' -> B' -> C')
  (u : A -> A') (v : B -> B') (w : C -> C')
  (square : forall a b, w (m a b) = n (u a) (v b)).
Local Notation raw := (hetero_raw_total824 A B C m).
Local Notation raw' := (hetero_raw_total824 A' B' C' n).
Local Notation project := (hetero_raw_projection824 A B C m).
Local Notation project' := (hetero_raw_projection824 A' B' C' n).

Definition hetero_pairing_map : raw -> raw' :=
  @functor_pushout (A * B) B C (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    (A' * B') B' C' (hetero_span_left824 A' B') (hetero_span_right824 A' B' C' n)
    (functor_prod u v) v w (fun p => 1) (fun p => square (fst p) (snd p)).

Local Definition corrected_south_meridian (a' : A') (b' : B') (c' : C')
  (q : n a' b' = c') :
  ap project' (hetero_raw_glue824 A' B' C' n a' b' @ ap (hetero_raw_south824 A' B' C' n) q)
  = merid a'.
Proof.
  destruct q.
  exact (ap (ap project') (concat_p1 _) @ hetero_raw_projection_glue824 A' B' C' n a' b').
Defined.

Definition hetero_pairing_map_meridian (a : A) (b : B) :
  ap project' (ap hetero_pairing_map (hetero_raw_glue824 A B C m a b)) = merid (u a).
Proof.
  refine (ap (ap project') (@functor_pushout_beta_pglue _ _ _
    (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    _ _ _ (hetero_span_left824 A' B') (hetero_span_right824 A' B' C' n)
    (functor_prod u v) v w (fun p => 1) (fun p => square (fst p) (snd p)) (a,b)) @ _).
  exact (ap (ap project') (whiskerR (concat_1p _) _) @ corrected_south_meridian _ _ _ (square a b)^).
Defined.

Definition hetero_pairing_square :
  functor_susp u o project == project' o hetero_pairing_map.
Proof.
  srapply Pushout_ind.
  1,2: reflexivity.
  intros [a b].
  rewrite (transport_paths_FlFr (f:=fun z => functor_susp u (project z))
              (g:=fun z => project' (hetero_pairing_map z))).
  apply moveR_Vp_p_inv; apply equiv_p1_1q.
  rewrite (ap_compose project (functor_susp u)), (ap_compose hetero_pairing_map project').
  exact (ap (ap (functor_susp u)) (hetero_raw_projection_glue824 A B C m a b)
    @ functor_susp_beta_merid u a @ (hetero_pairing_map_meridian a b)^).
Defined.
End HeterogeneousNaturality.

Section PairingEquivalences.
Context {A B C A' B' C' : Type} (m : A -> B -> C) (n : A' -> B' -> C')
  (u : A <~> A') (v : B <~> B') (w : C <~> C')
  (square : forall a b, w (m a b) = n (u a) (v b)).

Definition hetero_pairing_equiv :
  hetero_raw_total824 A B C m <~> hetero_raw_total824 A' B' C' n :=
  @equiv_pushout _ _ _ (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    _ _ _ (hetero_span_left824 A' B') (hetero_span_right824 A' B' C' n)
    (equiv_functor_prod' u v) v w (fun p => 1) (fun p => square (fst p) (snd p)).

Definition hetero_pairing_equiv_action (z : hetero_raw_total824 A B C m) :
  hetero_pairing_equiv z = hetero_pairing_map m n u v w square z := 1.

Definition hetero_susp_equiv : Susp A <~> Susp A' :=
  equiv_adjointify (functor_susp u) (functor_susp u^-1)
    (fun z => (functor_susp_compose u^-1 u z)^ @ functor2_susp (eisretr u) z @ functor_susp_idmap z)
    (fun z => (functor_susp_compose u u^-1 z)^ @ functor2_susp (eissect u) z @ functor_susp_idmap z).

Definition hetero_isotopy_left (lm : forall a, IsEquiv (m a)) (a' : A') : IsEquiv (n a').
Proof.
  refine (transport (fun t => IsEquiv (n t)) (eisretr u a') _).
  refine (isequiv_homotopic' (w oE Build_Equiv _ _ (m (u^-1 a')) (lm (u^-1 a')) oE v^-1) _).
  intro b'.
  exact (square (u^-1 a') (v^-1 b') @ ap (n (u (u^-1 a'))) (eisretr v b')).
Defined.

Definition hetero_isotopy_right (rm : forall b, IsEquiv (fun a => m a b)) (b' : B') :
  IsEquiv (fun a' => n a' b').
Proof.
  refine (transport (fun t => IsEquiv (fun a' => n a' t)) (eisretr v b') _).
  refine (isequiv_homotopic' (w oE Build_Equiv _ _ (fun a => m a (v^-1 b')) (rm (v^-1 b')) oE u^-1) _).
  intro a'.
  exact (square (u^-1 a') (v^-1 b') @ ap (fun t => n t (v (v^-1 b'))) (eisretr u a')).
Defined.

Definition hetero_isotopy_fibers (z : Susp A) :
  hfiber (hetero_raw_projection824 A B C m) z <~>
  hfiber (hetero_raw_projection824 A' B' C' n) (functor_susp u z) :=
  @equiv_functor_hfiber _ _ _ _ (hetero_raw_projection824 A B C m)
    (hetero_raw_projection824 A' B' C' n) hetero_pairing_equiv hetero_susp_equiv
    (hetero_pairing_square m n u v w square) z.

Definition hetero_isotopy_family `{Univalence}
  (lm : forall a, IsEquiv (m a)) (ln : forall a, IsEquiv (n a)) (z : Susp A) :
  hetero_family824 A B C m lm z <~> hetero_family824 A' B' C' n ln (functor_susp u z) :=
  (hetero_raw_fiber A' B' C' n ln (functor_susp u z))^-1 oE
    hetero_isotopy_fibers z oE hetero_raw_fiber A B C m lm z.

Definition hetero_isotopy_clutching `{Univalence} (lm : forall a, IsEquiv (m a)) (z : Susp A) :
  hetero_family824 A B C m lm z <~>
  hetero_family824 A' B' C' n (hetero_isotopy_left lm) (functor_susp u z) :=
  hetero_isotopy_family lm (hetero_isotopy_left lm) z.
End PairingEquivalences.
