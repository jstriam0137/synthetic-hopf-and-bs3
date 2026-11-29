From HoTT Require Import Basics Types Pointed.
Require DeloopedCoherence.
Local Open Scope path_scope.

Module HigherRebracketing.
Module C:=DeloopedCoherence.DeloopedCoherence.

(** A normalized coherence is a section on all composable strings, with a
    chosen value on the degenerate string. The fibers of evaluation encode
    the normalization proof, including its higher paths. *)
Section Strings.
Context `{Funext} {B:Type}{n:nat}{x:B}.
Let base:=C.identity_chain n x.
Let contracted:Contr (C.Chain n x) :=
  Build_Contr _ base (C.chain_contraction n x).
Context (P:C.Chain n x -> Type)(value:P base).
Definition normalized:= {s:forall c,P c & s base=value}.
Definition unique_normalized : Contr normalized.
Proof.
  let e:=constr:(@equiv_contr_forall H _ contracted P) in
  exact (contr_map_isequiv e value).
Defined.
End Strings.

(** Iterating identity types encodes parallel boundaries in each dimension.
    In particular, compatibility of normalized pentagon fillers has a
    filler of its own, and the same theorem applies again at the next level. *)
Fixpoint Fillers (height:nat)(T:Type) : Type :=
  match height with O=>Contr T | S k=>forall u v:T, Fillers k (u=v) end.
Fixpoint in_contractible (height:nat) : forall T, Contr T -> Fillers height T :=
  match height with
  | O=>fun T h=>h
  | S k=>fun T h u v=>@in_contractible k (u=v) _
  end.
Definition normalized_fillers `{Funext} {B:Type}{n:nat}{x:B}
  (P:C.Chain n x->Type)(value:P(C.identity_chain n x))(height:nat) :
  Fillers height (normalized P value) :=
  in_contractible height _ (unique_normalized P value).
End HigherRebracketing.
