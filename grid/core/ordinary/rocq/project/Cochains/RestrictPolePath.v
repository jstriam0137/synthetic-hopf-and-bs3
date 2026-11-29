(** Restriction preserves an observed equality on a containing face. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.RestrictAlong.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Pull.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (X : Type0).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec b := (region_sections17 pr le weak rank X b : Type0).
  Local Notation res := (restrict_region_sections17 pr le weak rank X).
  Local Notation along := (restrict_along pr le weak rank X).
  Context {A B V U : Reg} (l : region_inclusion V A) (r : region_inclusion V B)
    (j : region_inclusion U V) (l' : region_inclusion U A) (r' : region_inclusion U B).
  Definition restrict_pole_path (s : sec A) (t : sec B) (h : res l s = res r t)
    : res l' s = res r' t :=
    (along j l l' s)^ @ ap (res j) h @ along j r r' t.
End Pull.
