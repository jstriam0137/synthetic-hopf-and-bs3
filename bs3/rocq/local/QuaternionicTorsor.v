From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Classes.interfaces Require Import abstract_algebra.
From HoTT.Cubical Require Import DPath PathSquare.
From HoTT.Homotopy Require Import CayleyDickson HSpace HSpaceS1 Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require HopfStage.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module QuaternionicTorsor.
Notation C := (Sphere 1).
Notation mu := sgop_s1.
Notation bar := HopfStage.complex_conj.
Notation neg := HopfStage.complex_neg.
Local Notation I := HopfStage.real_imaginaroid.
Local Notation A := associative_sgop_s1.

(** The suspension diamond and its image under a pair of phase maps. *)
Definition canonical (s:C) : Diamond (neg North) s North s.
Proof.
  revert s. srapply Susp_ind; hnf.
  - apply diamond_v_sq. reflexivity.
  - apply diamond_h_sq. reflexivity.
  - intro a. apply diamond_twist.
Defined.

Definition draw {U V:Type}(f:C->U)(g:C->V)(s:C) :
  Diamond (f (neg North)) (f s) (g North) (g s).
Proof.
  refine (sq_GGGG _ _ _ _ _).
  2,4: apply ap.
  1,2,3,4: srapply (Join_rec_beta_jglue _ _ (fun a b=>jglue (f a) (g b))).
  refine (sq_cGcG _ _ _).
  1,2: exact (ap_V _ (jglue _ _)).
  exact (sq_ap _ (canonical s)).
Defined.

Definition attach {U V:Type}(f:C->U)(g:C->V)(s:C){a d:U}{b c:V}
  (ha:f (neg North)=a)(hd:f s=d)(hb:g North=b)(hc:g s=c) :
  jglue a c @ (jglue d c)^ = jglue a b @ (jglue d b)^.
Proof.
  symmetry. apply sq_path.
  rewrite <-ha, <-hd, <-hb, <-hc. exact (draw f g s).
Defined.

Definition index (a b c d:C) := mu (mu (mu (bar c) (bar a)) d) (bar b).

(** This factorization recovers the specified two-dimensional computation rule
    of the library multiplication by definitional equality. *)
Definition CD_factors `{Univalence} :
  @cd_op _ I A =
  Join_rec2 (Join C C) (fun a c=>joinl (mu a c)) (fun a d=>joinr (mu (bar a) d))
    (fun b c=>joinr (mu c b)) (fun b d=>joinl (mu (neg d) (bar b)))
    (fun _ _ _=>jglue _ _) (fun _ _ _=>(jglue _ _)^)
    (fun _ _ _=>jglue _ _) (fun _ _ _=>(jglue _ _)^)
    (fun a b c d=>attach (CayleyDickson.f I a c) (CayleyDickson.g I b c)
       (index a b c d) (lemma1 I a c) (lemma2 I A a b c d)
       (lemma3 I b c) (lemma4 I A a b c d)).
Proof. reflexivity. Defined.

Section Diagrams.
Context {U:Type}(a d b c:U).
Definition diagram:=
  {f:[C,neg North] ->* [U,a] & {ie:IsEquiv f &
   {g:[C,North] ->* [U,b] & {s:hfiber f d & g s.1=c}}}}.

Definition fill (D:diagram) :
  jglue a c @ (jglue d c)^=jglue a b @ (jglue d b)^ :=
  attach D.1 D.2.2.1 D.2.2.2.1.1 (point_eq D.1) D.2.2.2.1.2
      (point_eq D.2.2.1) D.2.2.2.2.

(** Recording the first endpoints makes the two circle maps pointed.
    Based maps from a circle into a 1-type form a set. The chosen
    preimage under the first map is contractible because it is an equivalence. *)
Definition diagram_set `{Univalence} (hu:IsTrunc 1 U) : IsHSet diagram.
Proof.
  simple refine (@istrunc_sigma _ _ _ _ _).
  - exact (@istrunc_pmap _ (-1) 0 [C,neg North] [U,a] (isconnected_sn (-1)) hu).
  - intro f. simple refine (@istrunc_sigma _ _ _ _ _). intro ie.
    simple refine (@istrunc_sigma _ _ _ _ _).
    + exact (@istrunc_pmap _ (-1) 0 [C,North] [U,b] (isconnected_sn (-1)) hu).

Defined.
End Diagrams.

Definition corners (U:Type):= (C->U->U)%type.
Definition recipe {U:Type}(ac ad bc bd:corners U):=
  forall (a b:C) (u v:U), diagram (ac a u) (bd b v) (bc b u) (ad a v).

Definition operation {U:Type}{ac ad bc bd:corners U}(D:recipe ac ad bc bd)
  : Join C C -> Join U U -> Join U U :=
  Join_rec2 _ (fun a c=>joinl (ac a c)) (fun a d=>joinr (ad a d))
    (fun b c=>joinr (bc b c)) (fun b d=>joinl (bd b d))
    (fun _ _ _=>jglue _ _) (fun _ _ _=>(jglue _ _)^)
    (fun _ _ _=>jglue _ _) (fun _ _ _=>(jglue _ _)^)
    (fun a b u v=>fill _ _ _ _ (D a b u v)).

Section Extend.
Context `{Univalence}
  {K:pType} (U:K->Type) (u0:U (point K))
  (total:Contr (sig U)) (conn:IsConnected (Tr 0) (U (point K)))
  (small:IsTrunc 1 (U (point K)))
  (ac ad bc bd:forall z:K,corners (U z)).
Local Notation origin:=(point K).
Local Definition cursor:sig U:=(origin;u0).
Local Definition P (w:sig U):=forall (a b:C)(v:U w.1),
  diagram (ac w.1 a w.2) (bd w.1 b v) (bc w.1 b w.2) (ad w.1 a v).
Context (D:recipe (ac origin)(ad origin)(bc origin)(bd origin)).
Local Definition seed:P cursor:=fun a b v=>D a b u0 v.

(** The total space of phases is contractible. Fixing the first input phase
    therefore extends the entire marked diamond. Connectedness of the base
    fiber and set-truncation give the computation rule on every first phase. *)
Definition continued z :recipe (ac z)(ad z)(bc z)(bd z):=
  fun a b u v=> (transport P (path_contr cursor (z;u)) seed) a b v.

Definition based:continued origin=D.
Proof.
  apply path_forall;intro a. apply path_forall;intro b.
  apply path_forall;intro u. apply path_forall;intro v.
  assert (h:merely (u0=u)).
  { exact (@merely_path_is0connected _ _ conn u0 u). }
  pose proof (diagram_set (ac origin a u) (bd origin b v) (bc origin b u) (ad origin a v) small) as ds.
  refine (Trunc_rec (fun p=>_) h); clear h. destruct p.
  unfold continued. rewrite (path_ishprop (path_contr cursor (origin;u0)) 1).
  reflexivity.
Defined.
End Extend.

Section Reindex.
Context `{Univalence} {K:pType} (U:K->Type) (u0:U (point K))
  (total:Contr (sig U)) (conn:IsConnected (Tr 0) (U (point K)))
  (small:IsTrunc 1 (U (point K)))
  (ac ad bc bd:forall z:K,corners (U z)).
Local Notation origin:=(point K).
Local Definition lifts {X:Type}(j:X <~> U origin)(r:corners X)(s:corners (U origin)):=
  forall h u, j (r h u)=s h (j u).

Definition reindex (X:Type)(j:X <~> U origin)(r t l m:corners X)
  (D:recipe r t l m)
  (p:lifts j r (ac origin))(q:lifts j t (ad origin))
  (h:lifts j l (bc origin))(k:lifts j m (bd origin)):
  {F:forall z:K, Join C C -> Join (U z) (U z) -> Join (U z) (U z) &
    forall a y, F origin a (functor_join j j y)=functor_join j j (operation D a y)}.
Proof.
  revert X j r t l m D p q h k. srapply equiv_induction_inv.
  intros r t l m D p q h k.
  assert (p':r=ac origin) by exact (path_forall _ _ (fun a=>path_forall _ _ (p a))).
  assert (q':t=ad origin) by exact (path_forall _ _ (fun a=>path_forall _ _ (q a))).
  assert (h':l=bc origin) by exact (path_forall _ _ (fun a=>path_forall _ _ (h a))).
  assert (k':m=bd origin) by exact (path_forall _ _ (fun a=>path_forall _ _ (k a))).
  clear p q h k. destruct p'^,q'^,h'^,k'^.
  exists (fun z=>operation (continued U u0 total ac ad bc bd D z)).
  intros a y. rewrite (based U u0 total conn small ac ad bc bd D).
  exact (ap (operation D a) (functor_join_idmap y) @ (functor_join_idmap _)^).
Defined.
End Reindex.

Definition original `{Univalence} :
  recipe mu (fun a=>mu (bar a)) (fun b c=>mu c b) (fun b d=>mu (neg d) (bar b)).
Proof.
  intros a b c d. exists (@Build_pMap [C,neg North] [C,mu a c] (CayleyDickson.f I a c) (lemma1 I a c)).
  simple refine (_;_).
  - unfold CayleyDickson.f. change (IsEquiv (mu a o (mu c o neg))).
    assert (ne:IsEquiv neg) by exact (isequiv_homotopic idmap (fun x=>(HopfStage.complex_neg_id x)^)).
    pose (translations:=@isequiv_hspace_left_op _ (psphere 1) hspace_s1 (isconnected_sn (-1))).
    exact (@isequiv_compose _ _ _ (mu c o neg) (@isequiv_compose _ _ _ neg ne (mu c) (translations c))
       (mu a) (translations a)).
  - exact (@Build_pMap [C,North] [C,mu c b] (CayleyDickson.g I b c) (lemma3 I b c);
     ((index a b c d;lemma2 I A a b c d);lemma4 I A a b c d)).
Defined.

Local Definition fourth `{Univalence} (b d:C) : mu (neg d) (bar b)=mu (neg (bar b)) d.
Proof.
  refine (ap (fun t=>mu t (bar b)) (HopfStage.complex_neg_id d) @
    commutative_sgop_s1 d (bar b) @ _).
  exact (ap (fun t=>mu t d) (HopfStage.complex_neg_id (bar b))^).
Defined.


Section PathTorsor.
Context `{Univalence} {K:pType} (e:psphere 1 <~>* loops K).
Local Notation U z:=(point K=z).
Local Definition action z (a:C)(u:U z):U z:=e a @ u.
(** Any based circle equivalence into a loop space preserves circle multiplication. *)
Definition coordinates : forall a b:C, e (mu a b)=e a @ e b.
Proof.
  pose (er:=pointed_equiv_equiv e).
  assert (ty: IsTrunc 1 (loops K)).
  { exact (istrunc_equiv_istrunc _ er). }
  pose (u:=point_eq e).
  simple refine (@wedge_incl_elim _ (-1) (-1) C North (isconnected_sn (-1))
    C North (isconnected_sn (-1)) (fun a b=>e (mu a b)=e a @ e b) _ _ _ _).
  - intro b. exact (ap e (leftidentity_s1 b) @ (concat_1p _)^ @ whiskerR u^ (e b)).
  - intro a. exact (ap e (rightidentity_s1 a) @ (concat_p1 _)^ @ whiskerL (e a) u^).
  - change ((1 @ (concat_1p (e North))^) @ whiskerR u^ (e North) =
            (1 @ (concat_p1 (e North))^) @ whiskerL (e North) u^).
    assert (unit_square:forall (t:loops K)(p:t=1),
      (1 @ (concat_1p t)^) @ whiskerR p^ t = (1 @ (concat_p1 t)^) @ whiskerL t p^).
    { intros t p. destruct p^. reflexivity. }
    exact (unit_square (e North) u).
Defined.

Definition calibration :
  { F:forall z:K, Join C C -> Join (U z) (U z) -> Join (U z) (U z) &
    forall x y, F (point K) x (functor_join e e y) =
      functor_join e e (operation original x y)}.
Proof.
  pose (er:=pointed_equiv_equiv e).
  assert (ct:Contr {z:K & U z}) by exact _.
  assert (cn:IsConnected (Tr 0) (U (point K))) by exact (isconnected_equiv' (Tr 0) C er (isconnected_sn (-1))).
  assert (sm:IsTrunc 1 (U (point K))) by exact (istrunc_equiv_istrunc _ er).
  simple refine (reindex (fun z=>U z) 1 ct cn sm
    action (fun z a=>action z (bar a)) action (fun z b=>action z (neg (bar b)))
    C er _ _ _ _ original _ _ _ _).
  - exact coordinates.
  - exact (fun a d=>coordinates (bar a) d).
  - exact (fun b c=>ap e (commutative_sgop_s1 c b) @ coordinates b c).
  - exact (fun b d=>ap e (fourth b d) @ coordinates (neg (bar b)) d).
Defined.

(** A fiberwise multiplication on quaternionic coordinates, natural in every
    path of the torus classifier, with the original BR product on the base fiber. *)
Definition coherent := calibration.1.
Definition at_origin (x y:Join C C):
  coherent (point K) x (functor_join e e y) = functor_join e e (@cd_op _ I A x y).
Proof.
  refine (calibration.2 x y @ ap (fun z=>functor_join e e z) _).
  exact ((ap (fun op=>op x y) CD_factors)^).
Defined.

Definition natural {z z':K}(p:z=z')(x:Join C C)(y:Join (U z) (U z)) :
  transport (fun t=>Join (U t) (U t)) p (coherent z x y) =
  coherent z' x (transport (fun t=>Join (U t) (U t)) p y).
Proof. destruct p. reflexivity. Defined.
End PathTorsor.

End QuaternionicTorsor.
