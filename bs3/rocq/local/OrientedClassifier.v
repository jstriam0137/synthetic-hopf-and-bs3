From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT.Homotopy Require Import WhiteheadsPrinciple.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** Inverting degree two on circle maps amounts to uniquely halving loops
    at every point.  This formulation does not require a localization HIT. *)
Definition LocalAwayFromTwo (T : Type) :=
  forall x : T, IsEquiv (fun p : x = x => p @ p).

Definition local_away_from_two_arrow `{Funext} (S T : Type)
  (h : LocalAwayFromTwo T) : LocalAwayFromTwo (S -> T).
Proof.
  intro f.
  pose (d := equiv_functor_forall_id (fun x : S =>
    Build_Equiv _ _ (fun p : f x = f x => p @ p) (h (f x)))).
  refine (@isequiv_commsq' _ _ _ _ _ d (equiv_ap10 f f) (equiv_ap10 f f) _ _ _ _).
  intro p. apply path_forall. intro x. exact (ap10_pp p p x)^.
Defined.

Definition local_away_from_two_embedding {X T : Type} (f : X -> T)
  (emb : IsEmbedding f) (h : LocalAwayFromTwo T) : LocalAwayFromTwo X.
Proof.
  intro x.
  exact (@isequiv_commsq' _ _ _ _ _ _ (ap f) (ap f)
     (fun p => (ap_pp f p p)^) (h (f x))
     (@isequiv_ap_isembedding _ _ f emb x x)
     (@isequiv_ap_isembedding _ _ f emb x x)).
Defined.

Local Definition ap_diagonal {X Z : Type} (m : X -> X -> Z)
  {a b : X} (p : a = b) :
  ap (fun t => m t t) p = ap (fun t => m t a) p @ ap (m b) p.
Proof. destruct p. reflexivity. Defined.

Local Definition ap_loop_square {X : Type} (x : X) (r : idpath x = idpath x) :
  ap (fun p : x = x => p @ p) r = r @ r.
Proof.
  refine (ap_diagonal (fun p q : x = x => p @ q) r @ _).
  apply concat2.
  - refine (ap_homotopic_id (@concat_p1 X x x) r @ _).
    exact (concat_p1 _ @ concat_1p _).
  - refine (ap_homotopic_id (@concat_1p X x x) r @ _).
    exact (concat_p1 _ @ concat_1p _).
Defined.

Definition local_away_from_two_deloop `{Univalence} (C : pType)
  (hc : IsConnected (Tr 1) C) (hl : LocalAwayFromTwo (loops C))
  : LocalAwayFromTwo C.
Proof.
  refine (conn_point_elim (-1) (fun x : C => IsEquiv (fun p : x = x => p @ p)) _).
  pose (sq := Build_pMap (A:=loops C) (B:=loops C) (fun p => p @ p) 1).
  apply (@isequiv_is0connected_isequiv_loops _ (loops C) (loops C)
           (isconnected_loops C) (isconnected_loops C) sq).
  refine (@isequiv_homotopic _ _ (fun r => r @ r) _ (hl (point (loops C))) _).
  intro r. symmetry.
  exact (concat_1p _ @ concat_p1 _ @ ap_loop_square (point C) r).
Defined.

(** The simply connected cover of the universe at T classifies families
    together with a trivialization after 1-truncating their classifying map. *)
Definition oriented_universe (T : Type) : pType :=
  [hfiber (@tr 1 Type) (tr T), (T;1)].

Definition oriented_universe_local_away_from_two `{Univalence} (T : Type)
  (local : LocalAwayFromTwo T) : LocalAwayFromTwo (oriented_universe T).
Proof.
  apply local_away_from_two_deloop.
  - exact (conn_map_to_O (O:=Tr 1) Type (tr T)).
  - pose (C := oriented_universe T).
    pose (forget := fun z : C => z.1).
    assert (s : IsTruncMap 0 forget).
    { intro X. napply (istrunc_equiv_istrunc _ (hfiber_fibration X _)). exact _. }
    set (T0 := forget (point C)).
    refine (local_away_from_two_embedding
      ((@equiv_fun T0 T0 o equiv_path T0 T0) o @ap _ _ forget (point C) (point C)) _ _).
    + refine (@istruncmap_compose (-1) _ _ _ (ap forget)
                (@equiv_fun T0 T0 o equiv_path T0 T0) _ _).
      * refine (@istruncmap_compose (-1) _ _ _ (equiv_path T0 T0)
                (@equiv_fun T0 T0) isembedding_equiv_fun _).
        intro e. apply istrunc_contr.
    + unfold T0, forget, C, oriented_universe.
      exact (local_away_from_two_arrow T T local).
Defined.
