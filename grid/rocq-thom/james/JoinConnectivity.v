(** Connectivity of the functorial join in either variable. *)
From HoTT Require Import Basics Types Pointed Truncations Extensions
  Homotopy.Join.Core Homotopy.Suspension Spaces.Spheres Spaces.Nat.Core.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition back_edge {Y : Type} (P : Y -> Type)
  {a b : Y} (q : a = b) (u : P a) (v : P b) :
  (transport P q u = v) <~> (u = transport P q^ v).
Proof. destruct q; apply equiv_idmap. Defined.

Definition pulled_edge {X Y : Type} (F : X -> Y) (P : Y -> Type)
  (d : forall x, P (F x)) {x y : X} (p : x = y)
  (q : F x = F y) (beta : ap F p = q) :
  d x = transport P q^ (d y).
Proof. destruct p, beta. reflexivity. Defined.

Definition pulled_section {X Y : Type} (F : X -> Y) (P : Y -> Type)
  (s : forall y, P y) {x y : X} (p : x = y)
  (q : F x = F y) (beta : ap F p = q) :
  pulled_edge F P (fun x => s (F x)) p q beta =
    back_edge P q _ _ (apD s q).
Proof. destruct p, beta. reflexivity. Defined.

Definition edge_homotopy {X Y : Type} (F : X -> Y) (P : Y -> Type)
  (d e : forall x, P (F x)) {x y : X} (p : x = y)
  (q : F x = F y) (beta : ap F p = q)
  (l : d x = e x) (r : d y = e y)
  (square : pulled_edge F P d p q beta @ ap (transport P q^) r =
            l @ pulled_edge F P e p q beta) :
  transport (fun t => d t = e t) p l = r.
Proof. destruct p, beta; cbn in *. rewrite concat_p1, ap_idmap, concat_1p in square. exact square^. Defined.

Section Left.
  Context `{Univalence} {m n : trunc_index} {A C B : Type}
    (f : A -> C) (cf : IsConnMap (Tr m) f) (cb : IsConnected (Tr n) B).
  Let F := @functor_join A B C B f idmap.
  Context (P : Join C B -> Type) (hp : forall x, IsTrunc (m +2+ n) (P x))
    (d : forall x, P (F x)).
  Let cone (x : C) := ExtensionAlong (const tt : B -> Unit)
    (fun _ => P (joinl x)) (fun b => transport P (jglue x b)^ (d (joinr b))).
  Local Instance cone_trunc (x : C) : IsTrunc m (cone x).
  Proof. apply (istrunc_extension_along_conn (n:=n)); exact _. Defined.
  Let old (a : A) : cone (f a) :=
    (fun _ => d (joinl a); fun b => pulled_edge F P d (jglue a b) _ (functor_join_beta_jglue f idmap a b)).
  Let cones := @extension_conn_map_elim (Tr m) A C f cf cone cone_trunc old.
  Let out : forall x, P x := Join_ind P (fun x => (cones.1 x).1 tt)
    (fun b => d (joinr b))
    (fun x b => (back_edge P (jglue x b) _ _)^-1 ((cones.1 x).2 b)).
  Local Definition out_edge (a : A) (b : B) :
    pulled_edge F P (fun x => out (F x)) (jglue a b) _ (functor_join_beta_jglue f idmap a b)
    = (cones.1 (f a)).2 b.
  Proof.
    refine (pulled_section F P out _ _ _ @ _).
    unfold out. rewrite Join_ind_beta_jglue. apply eisretr.
  Defined.
  Local Definition cone_path {x} (c e : cone x) (s : c = e) (b : B) :
    c.2 b = ap10 s..1 tt @ e.2 b.
Proof. destruct s. apply inverse, concat_1p. Defined.
  Definition join_left_extension : ExtensionAlong F P d.
  Proof.
    exists out. snapply Join_ind.
    - intro a; exact (ap10 (cones.2 a)..1 tt).
    - intro b; reflexivity.
    - intros a b. apply (edge_homotopy F P (fun x => out (F x)) d (jglue a b)
          _ (functor_join_beta_jglue f idmap a b)).
      rewrite concat_p1, out_edge. exact (cone_path _ _ (cones.2 a) b).
  Defined.
End Left.

Definition conn_functor_join_left `{Univalence} (m n : trunc_index) {A C B : Type}
  (f : A -> C) (cf : IsConnMap (Tr m) f) (cb : IsConnected (Tr n) B) :
  IsConnMap (Tr (m +2+ n)) (@functor_join A B C B f idmap).
Proof.
  apply conn_map_from_extension_elim; intros P hp d.
  exact (join_left_extension f cf cb P hp d).
Defined.

Definition conn_functor_join_right `{Univalence} (m n : trunc_index) {B D A : Type}
  (g : B -> D) (cg : IsConnMap (Tr m) g) (ca : IsConnected (Tr n) A) :
  IsConnMap (Tr (m +2+ n)) (@functor_join A B A D idmap g).
Proof.
  apply (conn_map_homotopic _ (join_sym D A o functor_join g idmap o join_sym A B)).
  - intro x. exact (ap (join_sym D A) (join_sym_nat idmap g x)^ @ join_sym_inv _ _ _).
  - refine (@conn_map_compose _ _ _ _ (join_sym A B) (join_sym D A o functor_join g idmap) _ _).
    refine (@conn_map_compose _ _ _ _ (functor_join g idmap) (join_sym D A) _ _).
    exact (conn_functor_join_left m n g cg ca).
Defined.

Definition conn_functor_join_both `{Univalence} (m n : trunc_index)
  {A B C D : Type} (f : A -> C) (g : B -> D)
  (cf : IsConnMap (Tr m) f) (cg : IsConnMap (Tr m) g)
  (cb : IsConnected (Tr n) B) (cc : IsConnected (Tr n) C) :
  IsConnMap (Tr (m +2+ n)) (functor_join f g).
Proof.
  apply (conn_map_homotopic _ (functor_join idmap g o functor_join f idmap)).
  - intro x. exact (functor_join_compose f (idmap : B -> B) (idmap : C -> C) g x)^.
  - apply conn_map_compose.
    + exact (conn_functor_join_left m n f cf cb).
    + exact (conn_functor_join_right m n g cg cc).
Defined.

Definition conn_functor_join_units `{Univalence} (t : trunc_index) (A : pType)
  (ht : IsConnected (Tr t.+1) A) (h0 : IsConnected (Tr 0) A) :
  IsConnMap (Tr ((t +2+ t) +2+ 0)) (functor_join (loop_susp_unit A) (loop_susp_unit A)).
Proof.
  apply conn_functor_join_both.
  1,2: by apply conn_map_loop_susp_unit.
  - exact h0.
  - change (IsConnected (Tr 0) (@North A = North)).
    apply isconnected_paths.
Defined.

Local Open Scope nat_scope.
Definition join_sphere_unit_conn `{Univalence} (k : nat) :
  IsConnMap (Tr (k + k.+2))
     (functor_join (loop_susp_unit (psphere k.+1)) (loop_susp_unit (psphere k.+1))).
Proof.
  assert (conn : forall k : nat, IsConnected (Tr 0) (psphere k.+1)).
  { intro j; induction j as [|j ih].
    - exact (isconnected_sn (-1)).
    - apply (@isconnected_pred 0). change (IsConnected (Tr 1) (Susp (psphere j.+1))).
      apply isconnected_susp. }
  destruct k as [|k].
  - exact (conn_functor_join_units (-1) (psphere 1) (conn 0) (conn 0)).
  - assert (add : forall a b : nat, (nat_to_trunc_index a +2+ nat_to_trunc_index b)%trunc =
                  nat_to_trunc_index (a + b.+2)).
    { induction a; intro b; [reflexivity | exact (ap trunc_S (IHa b))]. }
    pose proof (conn_functor_join_units k (psphere k.+2) (isconnected_sn k) (conn k.+1)) as u.
    assert (two : forall t : trunc_index, (t +2+ 0)%trunc = (t.+2)%trunc).
    { induction t as [|t ih]; [reflexivity | exact (ap trunc_S ih)]. }
    rewrite two, add, !nat_add_succ_r in u.
    rewrite !nat_add_succ_r. exact u.
Defined.
