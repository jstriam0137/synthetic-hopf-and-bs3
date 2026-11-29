(** The manuscript's bottom-cell connectivity argument in Coq-HoTT's
    cofiber convention. This orientation makes the included line literally
    the map used by the BS³ construction. *)
From HoTT Require Import Basics Types Truncations Colimits.Pushout Homotopy.Cofiber
  Modalities.ReflectiveSubuniverse.

Definition connected_cofiber_inclusion (n : trunc_index) {A B : Type}
  (f : A -> B) (c : IsConnected n A) : IsConnMap n (cofib f).
Proof.
  pose (p := functor_pushout (f:=f) (g:=idmap : A -> A)
    (f':=f) (g':=const_tt A) idmap idmap (const_tt A)
    (fun _ => idpath) (fun _ => idpath)).
  change (IsConnMap n (p o pushl' f (idmap : A -> A))).
  refine (@conn_map_compose n _ _ _ _ p
    (@conn_map_isequiv n _ _ _ (isequiv_pushout_isequiv' f (idmap : A -> A))) _).
  exact (@conn_map_functor_pushout n _ _ _ _ _ _ f (idmap : A -> A)
    f (const_tt A) idmap idmap (const_tt A) (fun _ => idpath) (fun _ => idpath)
    (@conn_map_isequiv n A A idmap _) (@conn_map_isequiv n B B idmap _)
    (@conn_map_to_unit_isconnected n A c)).
Defined.
