From HoTT Require Import Basics Types Pointed Truncations Truncations.Constant
  HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Circle Spheres.
Require Import ProjectivePlane QuaternionicCircleBundle FiniteOrbitDelooping.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** A map from a connected type to a 1-type is null if it kills every
    loop at one point. Weak constancy factors path application through
    mere paths, so no choice of paths through the domain is required. *)
Definition null_from_loops `{Univalence} {A Z : Type} (a : A) (c : IsConnected (Tr 0) A)
  (t : IsTrunc 1 Z) (f : A -> Z) (k : forall p : a=a, ap f p = 1) :
  forall x, f a = f x.
Proof.
  intro x. refine (@merely_rec_hset _ _ (@ap _ _ f a x) _ _ (@merely_path_is0connected _ A c a x)).
  intros p q. destruct q. apply k.
Defined.

Definition normally_generating_loop {W : Type} {w : W} (u : w=w) :=
  forall (Z : Type) (t : IsTrunc 1 Z) (f : W -> Z),
    ap f u = 1 -> forall p : w=w, ap f p = 1.

Local Definition conjugate_identity {Z : Type} {x y : Z} {p : x=x} {q : y=y}
  (b : x=y) (h : p @ b = b @ q) : (p=1) <-> (q=1).
Proof. destruct b. rewrite concat_p1, concat_1p in h. destruct h. split; exact idmap. Defined.

Definition simply_connected_orbit_pushout `{Univalence} {A L W : Type}
  (a : A) (l : A -> L) (r : A -> W)
  (ca : IsConnected (Tr 0) A) (cl : IsConnected (Tr 0) L) (cw : IsConnected (Tr 0) W)
  (surj : forall p : l a = l a, merely (hfiber (@ap _ _ l a a) p))
  (u : a=a) (k : ap l u = 1) (gen : normally_generating_loop (ap r u)) :
  IsConnected (Tr 1) (Pushout l r).
Proof.
  apply isconnected_from_elim. intros Z hz f.
  pose (Lmap := f o pushl' l r). pose (Wmap := f o pushr' l r).
  pose (b := fun x => ap f (pglue' l r x)).
  assert (comp : forall p : a=a, (ap Lmap (ap l p) = 1) <-> (ap Wmap (ap r p) = 1)).
  { intro p. apply (conjugate_identity (b a)).
    rewrite <- !ap_compose. exact (concat_Ap b p). }
  assert (right_kill : forall q : r a = r a, ap Wmap q = 1).
  { apply (gen Z _ Wmap). apply (fst (comp u)). rewrite k. reflexivity. }
  assert (left_kill : forall q : l a = l a, ap Lmap q = 1).
  { intro q. pose proof (surj q) as e. strip_truncations. destruct e as [p e].
    destruct e. exact (snd (comp p) (right_kill _)). }
  pose (bl := null_from_loops (l a) cl hz Lmap left_kill).
  pose (br := null_from_loops (r a) cw hz Wmap right_kill).
  pose (cross := (bl (l a) @ b a) @ (br (r a))^).
  exists (Lmap (l a)). refine (Pushout_ind _ (fun x => (bl x)^) (fun y => (cross @ br y)^) _).
  intro x. pose proof (@merely_path_is0connected _ A ca a x) as p. strip_truncations. destruct p.
  rewrite (@transport_paths_Fl _ _ f).
  change ((b a)^ @ (bl (l a))^ = (((bl (l a) @ b a) @ (br (r a))^) @ br (r a))^).
  rewrite concat_pV_p. apply inverse. apply inv_pp.
Defined.
