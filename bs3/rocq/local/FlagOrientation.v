From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDisk.
Local Open Scope path_scope.

(** A two-dimensional loop on a single triangle gives a map from the
    flagged sphere. The punctured-disk contraction shows that every map
    arises uniquely from a vertex value and one such loop. *)
Local Definition constant_filling (P:FlagPresentation) {Y:Type} (y:Y) (t:flag_triangle P) :
  triangle_word P (const y) (fun _=>1) t = 1.
Proof.
  unfold triangle_word, const. rewrite !ap_const. reflexivity.
Defined.

Definition triangle_spike {Y:Type} (P:FlagPresentation) (sel:flag_triangle P -> Bool)
   (y:Y) (u:idpath y=idpath y) : flag_cells P Y :=
   (const y; (fun _=>1; fun t=>constant_filling P y t @ (if sel t then u else 1))).

Definition flag_spike_map `{Funext} {Y:Type} (P:FlagPresentation) (sel:flag_triangle P -> Bool)
   (y:Y) (u:idpath y=idpath y) : flag_realization P -> Y :=
   (flag_cells_equiv P Y)^-1 (triangle_spike P sel y u).

Definition flag_spike_change `{Funext} {Y:Type} {P Q:FlagPresentation} (r:P=Q)
  (sel:flag_triangle Q -> Bool) (y:Y) (u:idpath y=idpath y) :
  flag_spike_map Q sel y u o equiv_path _ _ (ap flag_realization r) ==
  flag_spike_map P (sel o transport flag_triangle r) y u.
Proof. destruct r. reflexivity. Defined.

Local Definition face_root (f:flag_triangle full_presentation) : Bool :=
 match f with inl _=>false | inr _=>true end.

Local Definition residual {Y:Type} (c:flag_cells disk_presentation Y) :=
  triangle_word full_presentation c.1 c.2.1 (inr tt) = 1.

Local Definition gather {Y:Type} (c:flag_cells full_presentation Y) :
  {d : flag_cells disk_presentation Y & residual d} :=
  ((c.1; (c.2.1; fun t => c.2.2 (inl t))); c.2.2 (inr tt)).
Local Definition assemble {Y:Type} (p:{d : flag_cells disk_presentation Y & residual d}) :
 flag_cells full_presentation Y.
Proof.
  exists p.1.1, p.1.2.1. intros [t|[]]; [exact (p.1.2.2 t) | exact p.2].
Defined.
Local Definition equiv_assemble `{Funext} (Y:Type) :
 {d : flag_cells disk_presentation Y & residual d} <~> flag_cells full_presentation Y.
Proof.
  refine (equiv_adjointify assemble gather _ _).
  - intros [v [e f]]. apply (ap (fun w => (v;(e;w)))), path_forall. intros [t|[]]; reflexivity.
  - intros [[v [e f]] r]. reflexivity.
Defined.
Local Definition disk_spike {Y:Type} (y:Y) : flag_cells disk_presentation Y :=
 triangle_spike disk_presentation (const false) y 1.
Local Definition disk_spike_equiv `{Funext} (Y:Type) : Y <~> flag_cells disk_presentation Y.
Proof.
  refine (equiv_adjointify disk_spike (fun c=>c.1 V_v00) _ _).
  - intro c. exact (FlagDisk.disk_cells_contract _ (disk_spike (c.1 V_v00)) @ (FlagDisk.disk_cells_contract _ c)^).
  - reflexivity.
Defined.
Definition numeric_spike_is_equiv `{Funext} {Y:Type} :
 IsEquiv (fun c : {y:Y & idpath y=idpath y} => triangle_spike full_presentation face_root c.1 c.2).
Proof.
  refine (isequiv_homotopic (equiv_assemble Y oE equiv_functor_sigma_pb (Q:=residual) (disk_spike_equiv Y)) _).
  intros [y u]. apply (ap (fun w => (const y; (fun _ => 1;w)))).
  apply path_forall. intros [d|[]]; [reflexivity|].
  symmetry. exact (concat_1p u).
Defined.

Local Definition ap3 {A B C D} (f:A->B->C->D) {a a' b b' c c'}
 (p:a=a') (q:b=b') (r:c=c') : f a b c = f a' b' c'.
Proof. destruct p,q,r. reflexivity. Defined.
Local Definition ap3_left {A B C D} (f:A->B->C->D) {a a'} (b:B) (c:C) (p:a=a') :
 ap3 f p (idpath b) (idpath c) = ap (fun z=>f z b c) p.
Proof. destruct p. reflexivity. Defined.
Local Definition ap3_mid {A B C D} (f:A->B->C->D) (a:A) {b b'} (c:C) (p:b=b') :
 ap3 f (idpath a) p (idpath c) = ap (fun z=>f a z c) p.
Proof. destruct p. reflexivity. Defined.
Local Definition ap3_right {A B C D} (f:A->B->C->D) (a:A) (b:B) {c c'} (p:c=c') :
 ap3 f (idpath a) (idpath b) p = ap (fun z=>f a b z) p.
Proof. destruct p. reflexivity. Defined.

Local Definition word_on_three {Y:Type} P (y:Y) (t:flag_triangle P) (a b c:y=y) :=
  a @ ap (const y) (flag_12 P t) @ b @ ap (const y) (flag_23 P t) @ c^ @ (ap (const y) (flag_01 P t))^.
Local Definition word_on_edge_path {Y:Type} P (y:Y) (t:flag_triangle P)
   {g h : edge_values P (const y)} (s:g=h) :
 ap (fun k=>triangle_word P (const y) k t) s =
 ap3 (word_on_three P y t) (apD10 s (flag_first P t)) (apD10 s (flag_last P t)) (apD10 s (flag_long P t)).
Proof. destruct s. reflexivity. Defined.
Local Definition fill_on_edge_path `{Funext} {Y:Type} P (y:Y)
  (g h : edge_values P (const y)) (s:g=h)
  (c : forall t, triangle_word P (const y) g t = 1)
  (d : forall t, triangle_word P (const y) h t = 1)
  (w : forall t, (ap (fun k => triangle_word P (const y) k t) s)^ @ c t = d t) :
  @exist _ (fun v => {e : edge_values P v & forall t, triangle_word P v e t=1}) (const y) (g;c)
  = (const y;(h;d)).
Proof.
 apply (ap (exist _ (const y))). snapply path_sigma'. 1: exact s.
 apply path_forall. intro t.
 refine (transport_forall_constant s c t @ _).
 refine (transport_paths_Fl s (c t) @ w t).
Defined.

(** Each consecutive pair shares the indicated edge. The first and last
    flags differ by reversal of all three signs. *)
Inductive Step := s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8.
Inductive Station := k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | k9.
Local Definition start s := match s with | s0 => k0 | s1 => k1 | s2 => k2 | s3 => k3 | s4 => k4 | s5 => k5 | s6 => k6 | s7 => k7 | s8 => k8 end.
Local Definition finish s := match s with | s0 => k1 | s1 => k2 | s2 => k3 | s3 => k4 | s4 => k5 | s5 => k6 | s6 => k7 | s7 => k8 | s8 => k9 end.
Definition station_flag (k:Station) (f:flag_triangle full_presentation) : Bool :=
 match k,f with
 | k0, inr tt => true
 | k1, inl F_t10001 => true
 | k2, inl F_t10002 => true
 | k3, inl F_t10012 => true
 | k4, inl F_t11012 => true
 | k5, inl F_t11010 => true
 | k6, inl F_t11020 => true
 | k7, inl F_t11120 => true
 | k8, inl F_t11121 => true
 | k9, inl F_t11101 => true
 | _,_ => false end.
Local Definition crosses s (e:UnitEdge) : Bool :=
 match s,e with
 | s0, E_a0001 => true
 | s1, E_b1000 => true
 | s2, E_c1002 => true
 | s3, E_a1102 => true
 | s4, E_b1101 => true
 | s5, E_c1100 => true
 | s6, E_a2110 => true
 | s7, E_b1112 => true
 | s8, E_c1111 => true
 | _,_ => false end.

Local Definition slot0 {Y:Type} (y:Y) := Build_Equiv _ _ (@FlagCells.reduced_word Y y (inl true)) (FlagCells.reduced_word_equiv (inl true)).
Local Definition lift0 {Y:Type} (y:Y) (u:idpath y=idpath y) :=
  (equiv_ap (slot0 y) (idpath y) (idpath y))^-1 u.
Local Definition lift0_beta {Y:Type} (y:Y) (u:idpath y=idpath y) : ap (slot0 y) (lift0 y u) = u :=
  eisretr (equiv_ap (slot0 y) (idpath y) (idpath y)) u.

Local Definition slot1 {Y:Type} (y:Y) := Build_Equiv _ _ (@FlagCells.reduced_word Y y (inl false)) (FlagCells.reduced_word_equiv (inl false)).
Local Definition lift1 {Y:Type} (y:Y) (u:idpath y=idpath y) :=
  (equiv_ap (slot1 y) (idpath y) (idpath y))^-1 u.
Local Definition lift1_beta {Y:Type} (y:Y) (u:idpath y=idpath y) : ap (slot1 y) (lift1 y u) = u :=
  eisretr (equiv_ap (slot1 y) (idpath y) (idpath y)) u.

Local Definition slot2 {Y:Type} (y:Y) := Build_Equiv _ _ (@FlagCells.reduced_word Y y (inr tt)) (FlagCells.reduced_word_equiv (inr tt)).
Local Definition lift2 {Y:Type} (y:Y) (u:idpath y=idpath y) :=
  (equiv_ap (slot2 y) (idpath y) (idpath y))^-1 u.
Local Definition lift2_beta {Y:Type} (y:Y) (u:idpath y=idpath y) : ap (slot2 y) (lift2 y u) = u :=
  eisretr (equiv_ap (slot2 y) (idpath y) (idpath y)) u.

Local Definition edge_shift {Y} (y:Y) (u:idpath y=idpath y) s (e:UnitEdge) : idpath y=idpath y :=
 if crosses s e then match s with | s0 => lift0 y u | s1 => lift1 y u | s2 => lift2 y u | s3 => lift0 y u | s4 => lift1 y u | s5 => lift2 y u | s6 => lift0 y u | s7 => lift1 y u | s8 => lift2 y u end else 1.
Local Definition hits s f := orb (station_flag (start s) f) (station_flag (finish s) f).
(** Both adjacent triangles traverse their common edge in the same
    position in the rank-ordered boundary word. The word at that edge is
    an equivalence, so we can choose an edge variation contributing u to
    both triangles. This moves a filling from one triangle to the next
    with its orientation reversed. *)
Local Definition shifted_word `{Funext} {Y} (y:Y) u s (f:flag_triangle full_presentation) :
  ap (fun k => triangle_word full_presentation (const y) k f) (path_forall _ _ (edge_shift y u s)) =
  constant_filling full_presentation y f @ (if hits s f then u else 1) @ (constant_filling full_presentation y f)^.
Proof.
  rewrite word_on_edge_path, !apD10_path_forall.
  destruct s; intros; destruct f as [[]|[]]; try reflexivity.
  all: cbn -[lift0 lift1 lift2 ap3]; rewrite !concat_1p, !concat_p1.
  all: first [ refine (ap3_left _ _ _ _ @ lift0_beta y u)
             | refine (ap3_mid _ _ _ _ @ lift1_beta y u)
             | refine (ap3_right _ _ _ _ @ lift2_beta y u) ].
Defined.

Local Definition hits_distinct s f : andb (station_flag (start s) f) (station_flag (finish s) f)=false.
Proof. destruct s, f as [[]|[]]; reflexivity. Defined.

Local Definition shift_fill {A} {x y:A} (p:x=y) (u:y=y) (a b:Bool) (h:andb a b=false) :
  (p @ (if orb a b then u else 1) @ p^)^ @ (p @ (if a then u else 1)) =
   p @ (if b then u^ else 1).
Proof.
 destruct p. destruct a,b; cbn in *.
 - exact (Empty_rec (true_ne_false h)).
 - rewrite !concat_1p, !concat_p1. apply concat_Vp.
 - rewrite !concat_1p, !concat_p1. reflexivity.
 - reflexivity.
Defined.

Local Definition slide_spike `{Funext} {Y} (y:Y) (u:idpath y=idpath y) s :
 triangle_spike full_presentation (station_flag (start s)) y u =
 triangle_spike full_presentation (station_flag (finish s)) y u^.
Proof.
  snapply (fill_on_edge_path full_presentation y _ _ (path_forall _ _ (edge_shift y u s))).
  intro f. rewrite shifted_word. exact (shift_fill (constant_filling full_presentation y f) u _ _ (hits_distinct s f)).
Defined.

Definition opposite_spikes `{Funext} {Y} (y:Y) (u:idpath y=idpath y) :
 triangle_spike full_presentation (station_flag k0) y u =
 triangle_spike full_presentation (station_flag k9) y u^.
Proof.
  refine (slide_spike y u s0 @ _).
  refine (slide_spike y u^ s1 @ _). rewrite inv_V.
  refine (slide_spike y u s2 @ _).
  refine (slide_spike y u^ s3 @ _). rewrite inv_V.
  refine (slide_spike y u s4 @ _).
  refine (slide_spike y u^ s5 @ _). rewrite inv_V.
  refine (slide_spike y u s6 @ _).
  refine (slide_spike y u^ s7 @ _). rewrite inv_V.
  exact (slide_spike y u s8).
Defined.
