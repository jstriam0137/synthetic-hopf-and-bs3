(** Coherence for changes of phase of the normalized diamond, allowing
    both the southern pole and its coordinates to move. *)
From HoTT Require Import Basics Types Cubical.DPath Cubical.PathSquare
  Homotopy.Suspension Homotopy.Join.Core Homotopy.HSpaceS1
  Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality QuaternionicImaginaroid.
Local Open Scope path_scope.

Definition twist_over {T U} (j:T->U) {e s:T} (p:e=s) :
  DPath (fun z=>Diamond (j s) (j z) (j e) (j z)) p
    (diamond_v_sq (j s) (j e) 1) (diamond_h_sq (j e) (j s) 1)
  := (dp_compose j (fun w=>Diamond (j s) w (j e) w) p)^-1 (diamond_twist (ap j p)).

Definition map_over_path {I} {P Q:I->Type} (m:forall z,P z->Q z)
  {i j:I} (p:i=j) {a:P i} {b:P j} (d:DPath P p a b)
  : DPath Q p (m i a) (m j b).
Proof. destruct p. exact (ap (m i) d). Defined.

Section Rephase.
  Context {T U:Type} (j:T->U) (e:T)
    (f:forall s z:T, Diamond (j s) (j z) (j e) (j z) -> Diamond s z e z)
    (n:forall s, f s e (diamond_v_sq (j s) (j e) 1) = diamond_v_sq s e 1)
    (h:forall s, f s s (diamond_h_sq (j e) (j s) 1) = diamond_h_sq e s 1).

  Definition rephase_cap_coherence :=
    (n e)^ @ ap (f e e) (diamond_symm (j e) (j e)) @ h e = diamond_symm e e.

  Definition rephase_twist (k:rephase_cap_coherence) {s:T} (p:e=s) :
    change_fiber_endpoints (P:=fun z=>Diamond s z e z) (n s) (h s)
        (map_over_path (f s) p (twist_over j p))
     = diamond_twist p.
  Proof. destruct p. exact k. Defined.
End Rephase.

Definition rephase_section_merid {A B:Type} (i:A->B) (a:A)
  : apD (fun z=>br_diamond B (functor_susp i z)) (merid a) =
    twist_over (functor_susp i) (merid a).
Proof.
  refine (dp_apD_compose (functor_susp i) (diamond_family B) (merid a)
    (br_diamond B) @ _).
  unfold twist_over. apply ap. rewrite functor_susp_beta_merid. apply br_diamond_beta.
Defined.

Definition inverse_zigzag {X} {x y z:X} (p:x=z) (q:y=z)
  : (p @ q^)^ = q @ p^ := inv_pp _ _ @ (inv_V q @@ 1).

Definition reverse_edges {X} {x x' y y':X}
  {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y}
  (d:PathSquare q p^ s r^) : PathSquare p q^ r s^ :=
  sq_path ((inverse_zigzag s p)^ @ ap inverse ((sq_path^-1 d)^) @ inverse_zigzag q r).

Definition reverse_diamond {A B} {a a':A} {b b':B}
  : Diamond a' a b' b -> Diamond a a' b b' := reverse_edges.

Definition reverse_vertical_edges {X} {x x' y:X} (p:x=y) (q:x'=y)
  : @reverse_edges X x x' y y p q p q (sq_path 1) = sq_path 1.
Proof. destruct p,q. reflexivity. Defined.

Definition reverse_horizontal_edges {X} {x y y':X} (p:x=y) (q:x=y')
  : @reverse_edges X x x y y' p q q p (sq_path (concat_pV q @ (concat_pV p)^))
    = sq_path (concat_pV p @ (concat_pV q)^).
Proof. destruct p,q. reflexivity. Defined.

Definition reverse_v {A B} (a a':A) (b:B)
  : reverse_diamond (diamond_v_sq a' a (idpath b)) = diamond_v_sq a a' 1
  := reverse_vertical_edges (jglue a b) (jglue a' b).

Definition reverse_h {A B} (a:A) (b b':B)
  : reverse_diamond (diamond_h_sq b' b (idpath a)) = diamond_h_sq b b' 1
  := reverse_horizontal_edges (jglue a b) (jglue a b').

Definition reverse_switch_edges {X} {x y:X} (p:x=y)
  : (reverse_vertical_edges p p)^ @ ap reverse_edges (cap_switch p)
     @ reverse_horizontal_edges p p = cap_switch p.
Proof. destruct p. reflexivity. Defined.

Definition reverse_edges_ind {X} (F:forall (x x' y y':X)
    (p:x=y) (q:x'=y') (r:x=y') (s:x'=y), PathSquare q p^ s r^ -> Type)
    (base:forall x, F x x x x 1 1 1 1 (sq_path 1))
    (x x' y y':X) (p:x=y) (q:x'=y') (r:x=y') (s:x'=y) (d:PathSquare q p^ s r^)
  : F x x' y y' p q r s d.
Proof.
  destruct p,r,q. rename x' into x. revert d. refine (equiv_ind sq_path _ _).
  intro h. change (1 @ 1 = s @ 1) in h.
  assert (ctr:Contr {t:x=x & 1 @ 1 = t @ 1}).
  { exact (contr_equiv' (hfiber (equiv_concat_r 1 x) (1@1))
      (equiv_functor_sigma_id (fun _=>equiv_path_inverse _ _))). }
  exact (transport (fun t:{t:x=x & 1 @ 1=t@1} => F x x x x 1 1 1 t.1 (sq_path t.2))
    (path_contr (1;1) (s;h)) (base x)).
Defined.

Definition reverse_edges_map {X Y} (f:X->Y)
    {x x' y y':X} {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y}
    {p':f x=f y} {q':f x'=f y'} {r':f x=f y'} {s':f x'=f y}
    (bp:ap f p=p') (bq:ap f q=q') (br:ap f r=r') (bs:ap f s=s') (d:PathSquare q p^ s r^)
  : map_oriented_square f bp bq br bs (reverse_edges d)
    = reverse_edges (map_oriented_square f bq bp bs br d).
Proof.
  destruct bp,bq,br,bs. revert x x' y y' p q r s d.
  srapply reverse_edges_ind. reflexivity.
Defined.

Definition diamond_map_reverse {A B A' B'} (f:A->A') (g:B->B')
    {a a':A} {b b':B} (d:Diamond a' a b' b)
  : diamond_map f g (reverse_diamond d) = reverse_diamond (diamond_map f g d)
  := reverse_edges_map (functor_join f g) _ _ _ _ d.

Definition diamond_rebase {A B} {a a' c c':A} {b b' d d':B}
  (r:a=c) (s:a'=c') (t:b=d) (u:b'=d')
  : Diamond a a' b b' -> Diamond c c' d d'.
Proof. destruct r,s,t,u. exact idmap. Defined.

Definition rebase_v {A B} {a a' c c':A} {b d:B} (r:a=c) (s:a'=c') (t:b=d)
  : diamond_rebase r s t t (diamond_v_sq a a' 1) = diamond_v_sq c c' 1.
Proof. destruct r,s,t. reflexivity. Defined.

Definition rebase_h {A B} {a c:A} {b b' d d':B} (r:a=c) (t:b=d) (u:b'=d')
  : diamond_rebase r r t u (diamond_h_sq b b' 1) = diamond_h_sq d d' 1.
Proof. destruct r,t,u. reflexivity. Defined.

Definition rebase_v_any {A B} {a a' c c':A} {b d:B}
  (r:a=c) (s:a'=c') (t u:b=d) (k:t=u)
  : diamond_rebase r s t u (diamond_v_sq a a' 1) = diamond_v_sq c c' 1.
Proof. destruct k. exact (rebase_v r s t). Defined.

Definition rebase_h_any {A B} {a c:A} {b b' d d':B}
  (r s:a=c) (t:b=d) (u:b'=d') (k:r=s)
  : diamond_rebase r s t u (diamond_h_sq b b' 1) = diamond_h_sq d d' 1.
Proof. destruct k. exact (rebase_h r t u). Defined.

Definition rebase_switch {A B} {a c:A} {b d:B}
  (r s:a=c) (t u:b=d) (h:r=s) (v:t=u)
  : (rebase_v_any r s t u v)^ @ ap (diamond_rebase r s t u) (diamond_symm a b)
    @ rebase_h_any r s t u h = diamond_symm c d.
Proof.
  destruct h,v,r,t. exact (concat_p1 _ @ concat_1p _ @ ap_idmap (diamond_symm a b)).
Defined.

Definition caps_compose {X Y Z} {x x':X} {y y':Y} {z z':Z}
  (p:x=x') (q:y=y') (r:z=z') (f:X->Y) (g:Y->Z)
  (n:f x=y) (h:f x'=y') (n':g y=z) (h':g y'=z')
  (k:n^ @ ap f p @ h=q) (k':n'^ @ ap g q @ h'=r)
  : (ap g n @ n')^ @ ap (g o f) p @ (ap g h @ h') = r.
Proof. destruct p,n,h,n',h',k,k'. reflexivity. Defined.

Definition map_over_path_apD {I} {P Q:I->Type} (m:forall z,P z->Q z)
  (g:forall z,P z) {x y:I} (p:x=y)
  : apD (fun z=>m z (g z)) p = map_over_path m p (apD g p).
Proof. destruct p. reflexivity. Defined.

Definition rephase_diamond {A B:Type} (i:A->B)
  (f:forall s z:Susp A,
    Diamond (functor_susp i s) (functor_susp i z) North (functor_susp i z)
       -> Diamond s z North z)
  (n:forall s, f s North (diamond_v_sq (functor_susp i s) North 1) = diamond_v_sq s North 1)
  (h:forall s, f s s (diamond_h_sq North (functor_susp i s) 1) = diamond_h_sq North s 1)
  (k:rephase_cap_coherence (functor_susp i) North f n h) (z:Susp A)
  : f South z (br_diamond B (functor_susp i z)) = br_diamond A z.
Proof.
  revert z. refine (Susp_ind (fun z=>f South z (br_diamond B (functor_susp i z))
                                     = br_diamond A z) (n South) (h South) _).
  intro a. refine (compare_pathovers _ (br_diamond A) (merid a) _ _ _).
  rewrite (map_over_path_apD (f South) (fun z=>br_diamond B (functor_susp i z))).
  refine (ap (fun d=>change_fiber_endpoints (P:=diamond_family A)
       (n South) (h South) (map_over_path (f South) (merid a) d))
       (rephase_section_merid i a) @ _).
  exact (rephase_twist (functor_susp i) North f n h k (merid a) @ (br_diamond_beta a)^).
Defined.

Section Turning.
  Context {T U:Type} (j:T->U) (e:T) (f g:T->T->U->T).
  Context (l0:forall s z, f s z (j s)=z) (l1:forall s z, f s z (j z)=s)
          (r0:forall s z, g s z (j e)=z) (r1:forall s z, g s z (j z)=e).
  Context (ld:forall s, l0 s s=l1 s s) (rd:forall s, r0 s e=r1 s e).

  Local Definition change_labels s z := diamond_rebase (l0 s z) (l1 s z) (r0 s z) (r1 s z).
  Local Definition change_phase s z := @diamond_map _ _ _ _ (f s z) (g s z) (j s) (j z) (j e) (j z).
  Definition turned_diamond (s z:T) : Diamond (j s) (j z) (j e) (j z) -> Diamond s z e z
    := reverse_diamond o change_labels s z o change_phase s z.

  Local Definition v0 s := diamond_map_v (f s e) (g s e) (j s) (j e) (j e).
  Local Definition v1 s := rebase_v_any (l0 s e) (l1 s e) (r0 s e) (r1 s e) (rd s).
  Local Definition h0 s := diamond_map_h (f s s) (g s s) (j s) (j e) (j s).
  Local Definition h1 s := rebase_h_any (l0 s s) (l1 s s) (r0 s s) (r1 s s) (ld s).

  Definition turned_north s : turned_diamond s e (diamond_v_sq (j s) (j e) 1) = diamond_v_sq s e 1
    := ap reverse_diamond (ap (change_labels s e) (v0 s) @ v1 s) @ reverse_v s e e.
  Definition turned_south s : turned_diamond s s (diamond_h_sq (j e) (j s) 1) = diamond_h_sq e s 1
    := ap reverse_diamond (ap (change_labels s s) (h0 s) @ h1 s) @ reverse_h s e s.

  Definition turned_caps_cohere : rephase_cap_coherence j e turned_diamond turned_north turned_south.
  Proof.
    refine (caps_compose _ (diamond_symm e e) _
      (change_labels e e o change_phase e e) reverse_diamond
      (ap (change_labels e e) (v0 e) @ v1 e) (ap (change_labels e e) (h0 e) @ h1 e)
      (reverse_v e e e) (reverse_h e e e) _ (reverse_switch_edges (jglue e e))).
    exact (caps_compose _ _ _ (change_phase e e) (change_labels e e)
      (v0 e) (h0 e) (v1 e) (h1 e)
      (map_cap_switch (functor_join (f e e) (g e e))
        (functor_join_beta_jglue (f e e) (g e e) (j e) (j e)))
      (rebase_switch (l0 e e) (l1 e e) (r0 e e) (r1 e e) (ld e) (rd e))).
  Defined.
End Turning.

Section QuaternionTurning.
  Context `{Univalence}.
  Local Notation C := (Sphere 1).
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).

  Definition turn_left (s z x:C) := m (m s z) x.
  Definition turn_right (s z y:C) := m z y.
  Local Definition mir z : m z (j z) = North :=
    commutative_sgop_s1 _ _ @ (@cdi_susp_conjug_left_inv _ circle_imaginaroid z).
  Local Definition cancel_tail (s z:C) : turn_left s z (j z) = s
    := (associative_sgop_s1 s z (j z))^ @ ap (m s) (mir z) @ rightidentity_s1 s.
  Definition turn_l0 (s z:C) : turn_left s z (j s) = z
    := ap (fun t=>m t (j s)) (commutative_sgop_s1 s z) @ cancel_tail z s.
  Definition turn_l1 (s z:C) : turn_left s z (j z) = s :=
    cancel_tail s z @ (cancel_tail s s)^ @ turn_l0 s s.
  Definition turn_r0 (s z:C) : turn_right s z (j North) = z := rightidentity_s1 z.
  Definition turn_r1 (s z:C) : turn_right s z (j z) = North :=
    mir z @ (mir North)^ @ turn_r0 s North.
  Local Definition correct_diagonal {X} {x y:X} (p q:x=y)
    : q = p @ p^ @ q := ((concat_pV p @@ 1) @ concat_1p q)^.
  Definition turn_ld (s:C) : turn_l0 s s = turn_l1 s s
    := correct_diagonal (cancel_tail s s) (turn_l0 s s).
  Definition turn_rd (s:C) : turn_r0 s North = turn_r1 s North
    := correct_diagonal (mir North) (turn_r0 s North).

  Definition move_imaginary := turned_diamond j North turn_left turn_right turn_l0 turn_l1 turn_r0 turn_r1.

  (** The normalized diamond obeys the symmetry needed when the
      quaternionic vertex j is moved between the two input factors. *)
  Definition br_diamond_imaginary (z:C) :
    move_imaginary South z (br_diamond (Sphere 0) (j z)) = br_diamond (Sphere 0) z.
  Proof.
    apply (rephase_diamond (susp_neg Empty) move_imaginary
      (turned_north j North turn_left turn_right turn_l0 turn_l1 turn_r0 turn_r1 turn_rd)
      (turned_south j North turn_left turn_right turn_l0 turn_l1 turn_r0 turn_r1 turn_ld)).
    exact (turned_caps_cohere j North turn_left turn_right turn_l0 turn_l1
       turn_r0 turn_r1 turn_ld turn_rd).
  Defined.
End QuaternionTurning.
