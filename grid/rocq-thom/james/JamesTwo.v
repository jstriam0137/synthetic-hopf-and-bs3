(** The critical truncation of the second James stage. *)
From HoTT Require Import Basics Types Pointed Truncations Extensions Colimits.Pushout
  Homotopy.Wedge Homotopy.Suspension Spaces.Spheres Homotopy.HomotopyGroup.
From HoTT.WildCat Require Import Core Equiv.
From HoTT Require Import Spaces.Nat.Core.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition jfold (A : pType) := wedge_rec (@pmap_idmap A) (@pmap_idmap A).
Definition j2 (A : pType) := Pushout (wedge_incl A A) (jfold A).
Definition letter {A : pType} : A -> j2 A := pushr.
Definition word {A : pType} (x y : A) : j2 A := pushl (x,y).
Definition word_left {A : pType} (y : A) : word (point A) y = letter y :=
  pglue (f:=wedge_incl A A) (g:=jfold A) (wedge_inr y).
Definition word_right {A : pType} (x : A) : word x (point A) = letter x :=
  pglue (f:=wedge_incl A A) (g:=jfold A) (wedge_inl x).

Section Comparison.
  Context `{Univalence} {A : pType} {m : trunc_index}
    (wc : IsConnMap (Tr m) (wedge_incl A A))
    (ac : IsConnected (Tr 0) A).

  Definition letter_connected : IsConnMap (Tr m) (@letter A).
  Proof.
    apply conn_map_from_extension_elim. intros P HP d.
    pose (e := @extension_conn_map_elim (Tr m) _ _ (wedge_incl A A) wc
      (fun xy => P (pushl xy)) (fun xy => HP _) (fun w => (pglue w)^ # d (jfold A w))).
    assert (gl : forall w, transport P (pglue' (wedge_incl A A) (jfold A) w)
                            (e.1 (wedge_incl A A w)) = d (jfold A w)).
    { intro w. exact (ap (transport P (pglue w)) (e.2 w) @ transport_pV P _ _). }
    exact (Pushout_ind P e.1 d gl; fun _ => 1).
  Defined.

  Local Notation T := (Tr m.+1 (j2 A)).
  Local Notation singleton := (@tr m.+1 (j2 A)).
  Local Notation Ext a := (ExtensionAlong (@letter A) (fun _ => T)
                             (fun b => singleton (word b a))).

  Local Instance unique_extension a : IsHProp (Ext a)
    := @istrunc_extension_along_conn _ (-1) m _ _ letter letter_connected
         (fun _ => T) (fun _ => _) _.

  Definition base_extension : Ext (point A)
    := (singleton; fun b => ap singleton (word_right b)^).

  Definition extension_at (a : A) : Ext a :=
    Trunc_rec (fun p => transport (fun z => Ext z) p base_extension)
      (@merely_path_is0connected _ A ac (point A) a).

  Definition append_letter (a : A) : T -> T := Trunc_rec (extension_at a).1.
  Definition append_letter_beta (a b : A) :
    append_letter a (singleton (letter b)) = singleton (word b a) :=
    (extension_at a).2 b.

  Definition append_at_unit : append_letter (point A) == idmap.
  Proof.
    refine (Trunc_ind (fun t => append_letter (point A) t = t) _). intro z.
    exact (ap (fun e : Ext (point A) => e.1 z)
              (path_ishprop (extension_at (point A)) base_extension)).
  Defined.

  Definition append_equiv (a : A) : T <~> T.
  Proof.
    refine (Build_Equiv _ _ (append_letter a) _).
    refine (Trunc_rec (fun p => transport (fun b => IsEquiv (append_letter b)) p _)
      (@merely_path_is0connected _ A ac (point A) a)).
    exact (isequiv_homotopic idmap (fun z => (append_at_unit z)^)).
  Defined.
  Local Notation eta := (loop_susp_unit A).
  Local Notation L := (loops (psusp A)).
  Local Notation Ltr := (Tr m.+1 L).

  Local Definition unit_corner {X} {x : X} (v : x = x) (u : v = 1) :
    ap (fun a => v @ a) u @ concat_p1 v
    = ap (fun a => a @ v) u @ concat_1p v.
  Proof. revert v u; apply paths_ind_r; reflexivity. Defined.

  Local Definition decode_word (ab : A * A) : L :=
    eta (fst ab) @ eta (snd ab).

  Definition james_map : j2 A -> L.
  Proof.
    apply (Pushout_rec _ decode_word eta).
    apply wedge_ind_FlFr with
      (l := fun b => ap (fun a => eta b @ a) (point_eq eta) @ concat_p1 _)
      (r := fun b => ap (fun a => a @ eta b) (point_eq eta) @ concat_1p _).
    rewrite ap_compose, wedge_incl_beta_wglue, ap_1, concat_1p.
    rewrite (ap_compose (jfold A) eta wglue). unfold jfold. rewrite wedge_rec_beta_wglue.
    cbn. rewrite concat_p1. apply inverse, unit_corner.
  Defined.

  Definition decode_north : T -> Ltr := Trunc_functor _ james_map.
  Definition decode_south : T -> Tr m.+1 (@North A = South) :=
    Trunc_functor _ (fun p : L => p @ merid (point A)) o decode_north.

  Definition trunc_letter_ext {Y : Type} `{!IsTrunc m.+1 Y} (f g : T -> Y)
    (h : forall a, f (singleton (letter a)) = g (singleton (letter a))) : f == g.
  Proof.
    refine (Trunc_ind (fun t => f t = g t) _).
    exact (@conn_map_elim (Tr m) _ _ letter letter_connected
      (fun z => f (singleton z) = g (singleton z)) (fun _ => _) h).
  Defined.

  Local Notation beg := (@North A).
  Local Definition paths_to (z : Susp A) := Tr m.+1 (beg = z).

  Definition code : Susp A -> Type :=
    Susp_rec T T (fun a => path_universe_uncurried (append_equiv a)).

  Local Instance code_truncated z : IsTrunc m.+1 (code z).
  Proof.
    revert z. refine (Susp_ind (fun z => IsTrunc m.+1 (code z))
      (istrunc_truncation _ _) (istrunc_truncation _ _) _).
    intro a; apply path_ishprop.
  Defined.

  Definition code_merid (a : A) (z : T) :
    transport code (merid a) z = append_letter a z.
  Proof.
    refine (transport_compose idmap code (merid a) z @ _).
    refine (transport2 idmap (Susp_rec_beta_merid a) z @ _).
    apply (ap10 (transport_idmap_path_universe_uncurried (append_equiv a))).
  Defined.

  Local Definition paths_transport {x y : Susp A} (p : x = y) (q : beg = x) :
    transport paths_to p (tr q) = tr (q @ p).
  Proof. destruct p; exact (ap tr (concat_p1 q)^). Defined.

  Definition decode_merid (a : A) (t : T) :
    transport paths_to (merid a) (decode_north t)
    = decode_south (append_letter a t).
  Proof.
    revert t. apply (trunc_letter_ext _ _). intro b.
    refine (paths_transport (merid a) (eta b) @ _).
    refine (_ @ (ap decode_south (append_letter_beta a b))^).
    refine (ap (@tr m.+1 (beg = South)) _).
    change (eta b @ merid a =
                        (eta b @ (merid a @ (merid (point A))^)) @ merid (point A)).
    rewrite concat_pp_p, concat_pV_p. reflexivity.
  Defined.

  Local Definition section_along {X} (P Q : X -> Type) {x y : X} (p : x = y)
    (f : P x -> Q x) (g : P y -> Q y)
    (comm : forall u, transport Q p (f u) = g (transport P p u)) :
    transport (fun z => P z -> Q z) p f = g.
  Proof. destruct p. exact (path_forall _ _ comm). Defined.

  Definition decode : forall z : Susp A, code z -> paths_to z.
  Proof.
    refine (Susp_ind (fun z => code z -> paths_to z) decode_north decode_south _). intro a.
    apply section_along. intro t.
    exact (decode_merid a t @ ap decode_south (code_merid a t)^).
  Defined.

  Local Definition start : code beg := singleton (letter (point A)).
  Definition encode (z : Susp A) : paths_to z -> code z :=
    Trunc_rec (fun p => transport code p start).

  Definition decode_encode (z : Susp A) :
    forall t : paths_to z, decode z (encode z t) = t.
  Proof.
    refine (Trunc_ind (fun t => decode z (encode z t) = t) _).
    intro p. destruct p. exact (ap (@tr m.+1 L) (point_eq eta)).
  Defined.

  Definition encode_unit_back (t : T) :
    transport code (merid (point A))^ t = t.
  Proof.
    exact ((ap (transport code (merid (point A))^)
               (code_merid (point A) t @ append_at_unit t))^
            @ transport_Vp code (merid (point A)) t).
  Defined.

  Definition encode_decode : forall t : T, encode beg (decode_north t) = t.
  Proof.
    apply (trunc_letter_ext _ _). intro a.
    refine (transport_pp code (merid a) (merid (point A))^ start @ _).
    exact (encode_unit_back _ @ code_merid a start @ append_letter_beta a (point A)
            @ ap singleton (word_left a)).
  Defined.

  Definition james_critical_equiv : T <~> Ltr :=
    Build_Equiv T Ltr decode_north
      (isequiv_adjointify decode_north (encode beg) (decode_encode beg) encode_decode).

End Comparison.

Definition j2_pointed (A : pType) : pType := [j2 A, letter (point A)].
Definition j2_bottom (A : pType) : A ->* j2_pointed A :=
  Build_pMap letter 1.
Definition j2_loop (A : pType) : j2_pointed A ->* loops (psusp A) :=
  Build_pMap james_map (point_eq (loop_susp_unit A)).
Definition j2_loop_bottom (A : pType) : j2_loop A o* j2_bottom A ==* loop_susp_unit A.
Proof.
  snapply Build_pHomotopy; [reflexivity|]. cbn.
  rewrite !concat_1p. apply inverse, concat_pV.
Defined.

Section CriticalPi.
  Context `{Univalence}.
  Local Open Scope nat_scope.

  Definition pi_equiv_from_trunc (r : nat) {X Y : pType} (f : X ->* Y)
    (h : IsEquiv (fmap (pTr r) f)) : IsEquiv (fmap (pPi r) f).
  Proof.
    set (pX := @ptr r X). set (pY := @ptr r Y).
set (tf := @fmap pType pType isgraph_ptype isgraph_ptype (pTr r) (is0functor_ptr r) X Y f).
    set (e := Build_pEquiv tf h).
    pose (E := (emap (pPi r) e : pPi r (pTr r X) <~>* pPi r (pTr r Y))).
    refine (@cancelL_isequiv _ _ _ (fmap (pPi r) pY) (fmap (pPi r) f)
       (isequiv_pi_Tr r Y) _).
    refine (@isequiv_homotopic _ _ (E o (pequiv_pi_Tr r X)) _ _ _).
    intro x. refine ((fmap_comp (pPi r) pX (fmap (pTr r) f) x)^ @ _).
    refine (fmap2 (pPi r) (ptr_natural r f) x @ _).
    exact (fmap_comp (pPi r) f pY x).
  Defined.

  Definition j2_critical_pi (r : nat) {A : pType}
    (wc : IsConnMap (Tr r) (wedge_incl A A)) (ac : IsConnected (Tr 0) A) :
    IsEquiv (fmap (pPi (S r)) (j2_loop A)).
  Proof.
    apply pi_equiv_from_trunc.
    exact (equiv_isequiv (james_critical_equiv wc ac)).
  Defined.

  Definition j2_sphere_pi (k : nat) :
    IsEquiv (fmap (pPi (S (k+k.+2))) (j2_loop (psphere k.+2))).
  Proof.
    apply j2_critical_pi.
    - assert (add : forall a b : nat, (nat_to_trunc_index a +2+ nat_to_trunc_index b)%trunc =
                    nat_to_trunc_index (a + b.+2)).
      { induction a; intro b; [reflexivity | exact (ap trunc_S (IHa b))]. }
      rewrite <- add.
apply (@conn_map_wedge_incl _ k k); apply isconnected_sn.
    - assert (down : forall (n : nat) (X : Type), IsConnected (Tr n) X -> IsConnected (Tr 0) X).
      { induction n as [|n ih]; intros X c; [exact c | exact (ih X (@isconnected_pred n X c))]. }
      exact (down (S k) _ (isconnected_sn k)).
  Defined.
End CriticalPi.
