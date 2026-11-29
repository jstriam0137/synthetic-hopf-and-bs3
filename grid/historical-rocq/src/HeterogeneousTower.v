(** Naturality of the heterogeneous clutching family and of its shear to a join,
    including morphisms of pairings that need not be equivalences. *)
From HoTT Require Import Basics Types Tactics.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Suspension Join.Core.
From OctonionicHopf Require Import AlternateHeterogeneousHopf824 HeterogeneousProjection HeterogeneousNaturality.
Local Open Scope path_scope.
Set Universe Polymorphism.

Section ClutchingMorphism.
Context `{Univalence} {A B C A' B' C' : Type} (m : A -> B -> C) (n : A' -> B' -> C')
  (u : A -> A') (v : B -> B') (w : C -> C')
  (square : forall a b, w (m a b) = n (u a) (v b))
  (lm : forall a, IsEquiv (m a)) (ln : forall a, IsEquiv (n a)).
Local Notation F := (hetero_family824 A B C m lm).
Local Notation G := (hetero_family824 A' B' C' n ln).
Local Notation base := (functor_susp u).

Definition hetero_clutching_meridian (a : A) (b : B) :
  transport (fun z => G (base z)) (merid a) (v b) = w (transport F (merid a) b).
Proof.
  exact (transport_compose G base (merid a) (v b)
    @ ap (fun p : @North A' = @South A' => transport G p (v b)) (functor_susp_beta_merid u a)
    @ hetero_forward_transport824 A' B' C' n ln (u a) (v b)
    @ (square a b)^ @ ap w (hetero_forward_transport824 A B C m lm a b)^).
Defined.

Definition hetero_clutching_morphism (z : Susp A) : F z -> G (base z) :=
  Susp_ind (fun z => F z -> G (base z)) v w
    (fun a => dpath_arrow F (fun z => G (base z)) (merid a) v w (hetero_clutching_meridian a)) z.

Definition hetero_clutching_north (b : B) : hetero_clutching_morphism North b = v b := 1.
Definition hetero_clutching_south (c : C) : hetero_clutching_morphism South c = w c := 1.
Definition hetero_clutching_meridian_beta (a : A) :
  apD hetero_clutching_morphism (merid a) =
    dpath_arrow F (fun z => G (base z)) (merid a) v w (hetero_clutching_meridian a)
  := Susp_ind_beta_merid (fun z => F z -> G (base z)) v w _ a.

Definition hetero_clutching_total : sig F -> sig G :=
  fun t => (base t.1; hetero_clutching_morphism t.1 t.2).
End ClutchingMorphism.

Section ShearMeridian.
Context {A B C : Type} (m : A -> B -> C)
  (rm : forall b, IsEquiv (fun a => m a b)).
Local Notation tojoin := (hetero_raw_total_join824 A B C m rm).
Definition hetero_shear_meridian (a : A) (b : B) :
  ap tojoin (hetero_raw_glue824 A B C m a b) = jglue b (m a b).
Proof.
  refine (@equiv_pushout_pglue _ _ _ (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    (B * C) B C fst snd (hetero_shear824 A B C m rm)
    (equiv_idmap B) (equiv_idmap C) (fun p => 1) (fun p => 1) (a,b) @ _).
  exact (concat_p1 _ @ concat_1p _).
Defined.

Local Definition corrected_join_meridian (a : A) (b : B) (c : C) (p : m a b = c) :
  ap tojoin (hetero_raw_glue824 A B C m a b @ ap (hetero_raw_south824 A B C m) p) = jglue b c.
Proof.
  destruct p.
  exact (ap (ap tojoin) (concat_p1 _) @ hetero_shear_meridian a b).
Defined.
End ShearMeridian.

Section ShearNaturality.
Context {A B C A' B' C' : Type} (m : A -> B -> C) (n : A' -> B' -> C')
  (u : A -> A') (v : B -> B') (w : C -> C')
  (square : forall a b, w (m a b) = n (u a) (v b))
  (rm : forall b, IsEquiv (fun a => m a b)) (rn : forall b, IsEquiv (fun a => n a b)).
Local Notation tojoin := (hetero_raw_total_join824 A B C m rm).
Local Notation tojoin' := (hetero_raw_total_join824 A' B' C' n rn).
Local Notation mapped := (hetero_pairing_map m n u v w square).

Definition hetero_join_square : functor_join v w o tojoin == tojoin' o mapped.
Proof.
  srapply Pushout_ind.
  1,2: reflexivity.
  intros [a b].
  rewrite (transport_paths_FlFr (f:=fun z => functor_join v w (tojoin z))
                (g:=fun z => tojoin' (mapped z))).
  apply moveR_Vp_p_inv; apply equiv_p1_1q.
  rewrite (ap_compose tojoin (functor_join v w)), (ap_compose mapped tojoin').
  lhs napply (ap (ap (functor_join v w)) (hetero_shear_meridian m rm a b)).
  lhs napply functor_join_beta_jglue.
  symmetry.
  refine (ap (ap tojoin') (@functor_pushout_beta_pglue _ _ _
    (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    _ _ _ (hetero_span_left824 A' B') (hetero_span_right824 A' B' C' n)
    (functor_prod u v) v w (fun p => 1) (fun p => square (fst p) (snd p)) (a,b)) @ _).
  exact (ap (ap tojoin') (whiskerR (concat_1p _) _)
    @ corrected_join_meridian n rn _ _ _ (square a b)^).
Defined.
End ShearNaturality.

Local Definition total_map_path `{Funext} {X Y : Type} (P : X -> Type) (Q : Y -> Type)
  (f : X -> Y) (g : forall x, P x -> Q (f x)) {x y : X} (p : x = y)
  (h : forall b, transport (fun z => Q (f z)) p (g x b) = g y (transport P p b))
  (beta : apD g p = dpath_arrow P (fun z => Q (f z)) p (g x) (g y) h)
  (b : P x) (c : P y) (s : transport P p b = c) :
  ap (functor_sigma f g) (path_sigma' P p s) =
  path_sigma' Q (ap f p) ((transport_compose Q f p (g x b))^ @ h b @ ap (g y) s).
Proof.
  destruct p, s.
  assert (k : h b = 1).
  { exact ((apD10_path_forall _ _ h b)^ @ ap (fun r => ap10 r b) beta^). }
  rewrite k; reflexivity.
Defined.

Local Definition rebase_sigma_path {Y : Type} (Q : Y -> Type) {x y : Y}
  {p q : x = y} (e : p = q) (b : Q x) (c : Q y) (s : transport Q q b = c) :
  path_sigma' Q p (ap (fun r => transport Q r b) e @ s) = path_sigma' Q q s.
Proof.
  destruct e; rewrite concat_1p; reflexivity.
Defined.

Section RawChart.
Context `{Univalence} {A B C : Type} (m : A -> B -> C) (lm : forall a, IsEquiv (m a)).
Local Notation F := (hetero_family824 A B C m lm).
Local Notation raw := (hetero_raw_total824 A B C m).
Local Notation desc := (hetero_descent824 A B C m lm).
Local Notation flat := (equiv_pod_flatten desc).
Local Notation reindex := (hetero_flatten_reindex A B C m).

Definition hetero_chart_inverse : raw -> sig F :=
  @Pushout_rec (A * B) B C (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    (sig F) (fun b => @exist (Susp A) F North b) (fun c => @exist (Susp A) F South c)
    (fun ab => flatten_pod_glue desc (fst ab) (pf:=snd ab) 1).

Definition hetero_chart_inverse_glue (a : A) (b : B) :
  ap hetero_chart_inverse (hetero_raw_glue824 A B C m a b) =
    @path_sigma' (Susp A) F North South b (m a b) (merid a)
      (hetero_forward_transport824 A B C m lm a b @ 1).
Proof.
  exact (@Pushout_rec_beta_pglue (A * B) B C (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    (sig F) (fun b => @exist (Susp A) F North b) (fun c => @exist (Susp A) F South c)
    (fun ab => flatten_pod_glue desc (fst ab) (pf:=snd ab) 1) (a,b)).
Defined.

Local Definition chart_inverse_reindex : hetero_chart_inverse o reindex == flat^-1.
Proof.
  srapply Pushout_ind.
  1,2: intros [[] z]; reflexivity.
  intros [a b].
  rewrite (transport_paths_FlFr (f:=fun z => hetero_chart_inverse (reindex z))
              (g:=fun z => flat^-1 z)).
  apply moveR_Vp_p_inv; apply equiv_p1_1q.
  rewrite (ap_compose reindex hetero_chart_inverse).
  refine (ap (ap hetero_chart_inverse)
    (@equiv_pushout_pglue _ _ _
     (fun u : {a : A & B} => (tt; u.2) : {z : Unit & Unit_ind B z})
     (fun u : {a : A & B} => (tt; m u.1 u.2) : {z : Unit & Unit_ind C z})
     _ _ _ (hetero_span_left824 A B) (hetero_span_right824 A B C m)
     (equiv_sigma_prod0 A B) (equiv_contr_sigma (Unit_ind B))
     (equiv_contr_sigma (Unit_ind C)) (fun u => 1) (fun u => 1) (a;b)) @ _).
  refine (ap (ap hetero_chart_inverse) (concat_p1 _ @ concat_1p _) @ _).
  refine (hetero_chart_inverse_glue a b @ _).
  symmetry.
  exact (@Pushout_rec_beta_pglue _ _ _
    (fun u : {a : A & B} => (tt; u.2) : {z : Unit & Unit_ind B z})
    (fun u : {a : A & B} => (tt; m u.1 u.2) : {z : Unit & Unit_ind C z})
    (sig F) (fun z => (pushl z.1; z.2)) (fun z => (pushr z.1; z.2))
    (fun u => @flatten_pod_glue H _ _ _ _ _ desc u.1 u.2 (m u.1 u.2) 1)
    (a;b)).
Defined.

Definition hetero_chart_section (z : sig F) :
  hetero_chart_inverse (hetero_flatten824 A B C m lm z) = z :=
  chart_inverse_reindex (flat z) @ eissect flat z.

Definition hetero_chart_retraction (t : raw) :
  hetero_flatten824 A B C m lm (hetero_chart_inverse t) = t.
Proof.
  pose (E := hetero_flatten824 A B C m lm).
  exact (ap E (ap hetero_chart_inverse (eisretr E t)^ @ hetero_chart_section (E^-1 t)) @ eisretr E t).
Defined.
End RawChart.

Local Definition cancel_chart_edges {D : Type} {a b c d e f : D}
  (s : a=b) (r : b=c) (q : c=d) (t : d=e) (l : f=e) :
  s^ @ (s @ r @ q @ t @ l^) @ l = r @ (q @ t).
Proof. destruct s,r,q,t,l; reflexivity. Defined.

Section ClutchingTotalSquare.
Context `{Univalence} {A B C A' B' C' : Type} (m : A -> B -> C) (n : A' -> B' -> C')
  (u : A -> A') (v : B -> B') (w : C -> C')
  (square : forall a b, w (m a b) = n (u a) (v b))
  (lm : forall a, IsEquiv (m a)) (ln : forall a, IsEquiv (n a)).
Local Notation F := (hetero_family824 A B C m lm).
Local Notation G := (hetero_family824 A' B' C' n ln).
Local Notation E := (hetero_flatten824 A B C m lm).
Local Notation E' := (hetero_flatten824 A' B' C' n ln).
Local Notation src := (hetero_chart_inverse m lm).
Local Notation dst := (hetero_chart_inverse n ln).
Local Notation act := (hetero_clutching_morphism m n u v w square lm ln).
Local Notation total := (hetero_clutching_total m n u v w square lm ln).
Local Notation mapped := (hetero_pairing_map m n u v w square).
Local Notation base := (functor_susp u).

Local Definition total_edge (a : A) (b : B) :
  ap total (@path_sigma' (Susp A) F North South b (m a b) (merid a)
    (hetero_forward_transport824 A B C m lm a b @ 1)) =
  @path_sigma' (Susp A') G North South (v b) (w (m a b)) (merid (u a))
    (hetero_forward_transport824 A' B' C' n ln (u a) (v b) @ (square a b)^).
Proof.
  rewrite concat_p1.
  refine (total_map_path F G base act (merid a)
    (hetero_clutching_meridian m n u v w square lm ln a)
    (hetero_clutching_meridian_beta m n u v w square lm ln a)
    b (m a b) (hetero_forward_transport824 A B C m lm a b) @ _).
  refine (ap (fun s => @path_sigma' (Susp A') G North South (v b) (w (m a b))
             (ap base (merid a)) s) _ @ _).
  - unfold hetero_clutching_meridian.
    rewrite ap_V.
    exact (cancel_chart_edges _ _ _ _ _).
  - exact (rebase_sigma_path G (functor_susp_beta_merid u a) _ _ _).
Defined.

Local Definition corrected_inverse_edge (a : A') (b : B') (c : C') (p : n a b = c) :
  ap dst (hetero_raw_glue824 A' B' C' n a b @ ap (hetero_raw_south824 A' B' C' n) p) =
  @path_sigma' (Susp A') G North South b c (merid a) (hetero_forward_transport824 A' B' C' n ln a b @ p).
Proof.
  destruct p.
  exact (ap (ap dst) (concat_p1 _) @ hetero_chart_inverse_glue n ln a b).
Defined.

Definition hetero_inverse_chart_square : total o src == dst o mapped.
Proof.
  srapply Pushout_ind.
  1,2: reflexivity.
  intros [a b].
  rewrite (transport_paths_FlFr (f:=fun z => total (src z)) (g:=fun z => dst (mapped z))).
  apply moveR_Vp_p_inv; apply equiv_p1_1q.
  rewrite (ap_compose src total), (ap_compose mapped dst).
  refine (ap (ap total) (hetero_chart_inverse_glue m lm a b) @ total_edge a b @ _).
  symmetry.
  refine (ap (ap dst) (@functor_pushout_beta_pglue _ _ _
    (hetero_span_left824 A B) (hetero_span_right824 A B C m)
    _ _ _ (hetero_span_left824 A' B') (hetero_span_right824 A' B' C' n)
    (functor_prod u v) v w (fun p => 1) (fun p => square (fst p) (snd p)) (a,b)) @ _).
  exact (ap (ap dst) (whiskerR (concat_1p _) _) @ corrected_inverse_edge _ _ _ (square a b)^).
Defined.

Definition hetero_flatten_naturality (z : sig F) : E' (total z) = mapped (E z) :=
  ap (E' o total) (hetero_chart_section m lm z)^
    @ ap E' (hetero_inverse_chart_square (E z))
    @ hetero_chart_retraction n ln (mapped (E z)).

Definition hetero_family_join_naturality
  (rm : forall b, IsEquiv (fun a => m a b)) (rn : forall b, IsEquiv (fun a => n a b)) (z : sig F) :
  functor_join v w (hetero_family_total_join824 A B C m lm rm z) =
    hetero_family_total_join824 A' B' C' n ln rn (total z) :=
  hetero_join_square m n u v w square rm rn (E z)
    @ ap (hetero_raw_total_join824 A' B' C' n rn) (hetero_flatten_naturality z)^.
End ClutchingTotalSquare.
