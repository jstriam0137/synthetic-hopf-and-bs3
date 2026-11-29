(** The optional cofiber construction for the finite octonionic projection. *)
From HoTT Require Import Basics Types Truncations Modalities.ReflectiveSubuniverse
  Colimits.Pushout Homotopy.Suspension Spaces.Spheres.
Require Import SyntheticHopf.Spheres.Hopf.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

(** Collapse the bottom of a one-cell attachment. Pasting the two pushouts
    reduces the quotient to a suspension of the actual attaching domain. *)
Definition attachment_quotient {A B : Type} (f : A -> B) :
  Pushout (pushr' (const_tt A) f) (const_tt B) <~> Susp A.
Proof.
  refine (_ oE equiv_pushout_assoc (const_tt A) f (fun b : B => b) (const_tt B)).
  srefine (equiv_pushout (equiv_idmap A) (equiv_idmap Unit) _ _ _).
  - exact (Build_Equiv _ _ (pushr' (fun b : B => b) (const_tt B)) _)^-1%equiv.
  - intros a; reflexivity.
  - intros a; apply path_unit.
Defined.

(** The inclusion of the bottom has the connectivity of the attaching
    sphere. Express it as a pushout of the collapse of that sphere. *)
Definition connected_attachment_bottom (n : trunc_index) {A B : Type}
  (f : A -> B) (c : IsConnected n A) :
  IsConnMap n (pushr' (const_tt A) f).
Proof.
  pose (cobase := functor_pushout (f:=fun x : A => x) (g:=f)
    (f':=const_tt A) (g':=f) idmap (const_tt A) idmap
    (fun _ => idpath) (fun _ => idpath)).
  change (IsConnMap n (cobase o pushr' (fun x : A => x) f)).
  refine (@conn_map_compose n _ _ _ (pushr' (fun x : A => x) f) cobase
    (@conn_map_isequiv n _ _ _ (isequiv_pushout_isequiv (fun x : A => x) f)) _).
  unfold cobase.
  exact (@conn_map_functor_pushout n _ _ _ _ _ _ (fun x : A => x) f
    (const_tt A) f idmap (const_tt A) idmap (fun _ => idpath) (fun _ => idpath)
    (@conn_map_isequiv n A A idmap _) (@conn_map_to_unit_isconnected n A c)
    (@conn_map_isequiv n B B idmap _)).
Defined.

Section OctonionicCofiber.
  Context `{Univalence}.
  Definition octonionic_attachment : Type :=
    Pushout (const_tt (Sphere@{Set} 15)) octonionic_projection.
  Definition bottom8 : Sphere@{Set} 8 -> octonionic_attachment := pushr.
  Definition cone_vertex : octonionic_attachment := pushl tt.
  Definition attaching_path (x : Sphere@{Set} 15) :
    cone_vertex = bottom8 (octonionic_projection x) := pglue x.

  Definition attachment_maps (Z : Type) : (octonionic_attachment -> Z) <~>
    {d : (Unit -> Z) * (Sphere@{Set} 8 -> Z) &
      forall x : Sphere@{Set} 15, fst d tt = snd d (octonionic_projection x)}
    := equiv_pushout_unrec _ _ _.

  Definition bottom_quotient : Type := Pushout bottom8 (const_tt (Sphere@{Set} 8)).
  Definition relative_top_cell : bottom_quotient <~> Sphere@{Set} 16 :=
    attachment_quotient octonionic_projection.

  Definition bottom_connected : IsConnMap 14 bottom8 :=
    connected_attachment_bottom 14 octonionic_projection (isconnected_sn 13).

  Definition bottom_restriction (Z : Type) (t : IsTrunc 14 Z) :
    (octonionic_attachment -> Z) <~> (Sphere@{Set} 8 -> Z)
    := @equiv_o_conn_map 14 _ _ _ bottom8 bottom_connected
         (fun _ => Z) (fun _ => t).
End OctonionicCofiber.
