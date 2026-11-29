From HoTT Require Import Basics Types Truncations.
Require Import FlagCells.
Local Open Scope path_scope.
(** Full subcomplex spanned by the vertices satisfying a Boolean test. *)
Section Subcomplex.
Context (P:FlagPresentation)(keep:flag_vertex P->Bool).
Local Definition present (v:flag_vertex P):=keep v=true.
Definition sub_vertex := {v:flag_vertex P & present v}.
Definition sub_edge := {e:flag_edge P & present (flag_src P e) * present (flag_tgt P e)}%type.
Definition sub_triangle := {t:flag_triangle P & (present (flag_src P (flag_first P t)) *
 (present (flag_tgt P (flag_first P t)) * present (flag_tgt P (flag_last P t))))%type}.
Local Definition sub_src(e:sub_edge):sub_vertex:=(flag_src P e.1;fst e.2).
Local Definition sub_tgt(e:sub_edge):sub_vertex:=(flag_tgt P e.1;snd e.2).
Local Definition sub_first(t:sub_triangle):sub_edge := (flag_first P t.1;(fst t.2,fst (snd t.2))).
Local Definition sub_last(t:sub_triangle):sub_edge :=
 (flag_last P t.1;(transport present (flag_12 P t.1) (fst (snd t.2)), snd (snd t.2))).
Local Definition sub_long(t:sub_triangle):sub_edge :=
 (flag_long P t.1;(transport present (flag_01 P t.1) (fst t.2),
                   transport present (flag_23 P t.1) (snd (snd t.2)))).
Definition flag_subcomplex : FlagPresentation.
Proof.
 refine (Build_FlagPresentation sub_vertex sub_edge sub_src sub_tgt sub_triangle
   sub_first sub_last sub_long _ _ _).
 - intro t. apply path_sigma_hprop. apply flag_01.
 - intro t. apply path_sigma_hprop. apply flag_12.
 - intro t. apply path_sigma_hprop. apply flag_23.
Defined.
End Subcomplex.
