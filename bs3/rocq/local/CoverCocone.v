From HoTT Require Import Basics Types HFiber Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Modalities Require Import Descent.
Require Import CoverSpan.

Local Open Scope path_scope.

Section Cocone.
  Context `{Univalence} {X Y Z T : Type} (f : X -> Y) (g : X -> Z)
    (tf : IsTruncMap 1 f) (tg : IsTruncMap 1 g) (k : Pushout f g -> T).
  Let B := Pushout (Trunc_functor 2 f) (Trunc_functor 2 g).
  Let P := cover_span_family f g tf tg.
  Let J : sig P <~> Pushout f g := cover_span_total f g tf tg.

  Local Definition cover_cocone_connected (b : B) : IsConnected (Tr 2) (P b).
  Proof.
    refine (Pushout_ind (fun b => IsConnected (Tr 2) (P b))
       (conn_map_to_O (O:=Tr 2) Y) (conn_map_to_O (O:=Tr 2) Z) _ b).
    intro x. apply path_ishprop.
  Defined.

  (** The 2-truncation of the given cocone is constant on each
      2-connected fiber of the total-space projection. *)
  Local Definition cover_cocone_restrict (b : B) : Tr 2 (P b) -> Tr 2 T :=
    @Trunc_rec 2 (P b) (Tr 2 T) (istrunc_truncation 2 T)
      (fun t => tr (k (J (@exist B P b t)))).

  Definition cover_cocone_base (b : B) : Tr 2 T :=
    cover_cocone_restrict b (@center _ (cover_cocone_connected b)).

  Definition cover_cocone_map (b : B) (t : P b) :
    cover2_family T (cover_cocone_base b) :=
    (k (J (@exist B P b t)); ap (cover_cocone_restrict b)
      (@contr _ (cover_cocone_connected b) (tr t))^).

  Local Definition total_face_l (b : Tr 2 Y) (t : cover2_family Y b) :
    J (pushl b;t) = pushl t.1.
  Proof.
    destruct t as [y p]. destruct p.
    change (J (J^-1 (pushl y)) = pushl y).
    apply eisretr.
  Defined.

  Local Definition total_face_r (b : Tr 2 Z) (t : cover2_family Z b) :
    J (pushr b;t) = pushr t.1.
  Proof.
    destruct t as [z p]. destruct p.
    change (J (J^-1 (pushr z)) = pushr z).
    apply eisretr.
  Defined.

  Local Definition fiber_projection_truncated (V : Type) (b : Tr 2 V) :
    IsTruncMap 1 (@pr1 V (fun v => tr v = b)).
  Proof.
    intro v. napply (istrunc_equiv_istrunc _ (hfiber_fibration v _)). exact _.
  Defined.

  Context (kl : IsTruncMap 1 (k o pushl)) (kr : IsTruncMap 1 (k o pushr)).

  Local Definition total_faces_truncated (b : B) :
    IsTruncMap 1 (fun t : P b => k (J (b;t))).
  Proof.
    unshelve refine (Pushout_ind (fun b => IsTruncMap 1 (fun t : P b => k (J (b;t))))
      _ _ _ b).
    - intro y. refine (transport (IsTruncMap 1) (path_arrow _ _
          (fun t => (ap k (total_face_l y t))^)) _).
      exact (@istruncmap_compose 1 _ _ _ _ _ kl (fiber_projection_truncated Y y)).
    - intro z. refine (transport (IsTruncMap 1) (path_arrow _ _
          (fun t => (ap k (total_face_r z t))^)) _).
      exact (@istruncmap_compose 1 _ _ _ _ _ kr (fiber_projection_truncated Z z)).
    - intro x. apply path_ishprop.
  Defined.

  Definition cover_cocone_equiv (b : B) :
    P b <~> cover2_family T (cover_cocone_base b).
  Proof.
    refine (Build_Equiv _ _ (cover_cocone_map b) _).
    napply (OO_isequiv_mapino_isconnected (Tr 2) (Tr 1)).
    - apply O_lex_leq_Tr.
    - exact (@isconnected_pred 1 _ (cover_cocone_connected b)).
    - exact (conn_map_to_O (O:=Tr 2) T _).
    - apply (cancelL_mapinO (Tr 1) _ pr1).
      + apply fiber_projection_truncated.
      + exact (total_faces_truncated b).
  Defined.

  Definition cover_cocone_total_beta (b : B) (t : P b) :
    (cover_cocone_equiv b t).1 = k (J (b;t)) := 1.
End Cocone.
