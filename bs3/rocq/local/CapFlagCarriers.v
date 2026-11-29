From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Finite.
Require Import Hemisphere FlagCells SignedFlags AxisCharts DiagonalCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapFlagCarriers.
Inductive rank := corner | middle | face.
Section Triangle.
Context `{Funext} {I P:Type} `{Finite I,Finite P} (i:I)
  (inh:merely I) (other:forall j,merely (other_axis I j))
  (L:I->Type) (side:forall j,L j->P).
Local Notation C := (signed_axis_presentation I L).
Local Notation ax := (axis_color L i).
Local Notation dg := (diagonal_color inh other L side).
Local Notation I0 := (L i).
Context (normal:flag_vertex C->Bool).
Definition rank_vertex (t:flag_triangle C) (r:rank) : flag_vertex C :=
  match r with corner => flag_src C (flag_first C t) | middle => flag_tgt C (flag_first C t)
  | face => flag_tgt C (flag_last C t) end.
Local Definition which_i (t:flag_triangle C) : I0 := fst t.1 i.
Local Definition which_d (t:flag_triangle C) : P := side t.2.1 (fst t.1 t.2.1).
Local Definition which_n (t:flag_triangle C) : Bool := normal (rank_vertex t middle).
Local Definition axial_compatible t r : compatible (ax (rank_vertex t r)) (inl (which_i t)).
Proof.
  destruct r; [exact (axis_edge L i (flag_long C t))|exact (axis_edge L i (flag_last C t))|reflexivity].
Defined.
Local Definition diagonal_compatible t r : compatible (inl (which_d t)) (dg (rank_vertex t r)).
Proof.
  destruct r; [reflexivity|exact (diagonal_edge inh other L side (flag_first C t))|
    exact (diagonal_edge inh other L side (flag_long C t))].
Defined.
Local Definition mixed_middle t r : ax (rank_vertex t r)=inr tt ->
  dg (rank_vertex t r)=inr tt -> normal (rank_vertex t r)=which_n t.
Proof. destruct r; intros p q; [discriminate q|reflexivity|discriminate p]. Defined.

Definition labels := (Bool + (I0 + P))%type.
Definition axial_first (v:flag_vertex C) : labels :=
  match ax v with
  | inl s=>inr (inl s) | inr _=> match dg v with inl u=>inr (inr u) | inr _=>inl (normal v) end
  end.
Definition diagonal_first (v:flag_vertex C) : labels :=
  match dg v with
  | inl u=>inr (inr u) | inr _=> match ax v with inl s=>inr (inl s) | inr _=>inl (normal v) end
  end.
Definition allowed (t:flag_triangle C) (c:labels) : Type :=
  match c with inl b=>b=which_n t | inr (inl s)=>s=which_i t | inr (inr u)=>u=which_d t end.
Definition triangle_labels (t:flag_triangle C) (r:rank) :
  allowed t (axial_first (rank_vertex t r)) * allowed t (diagonal_first (rank_vertex t r)).
Proof.
  unfold axial_first,diagonal_first.
  pose proof (axial_compatible t r) as p. pose proof (diagonal_compatible t r) as q.
  pose proof (mixed_middle t r) as n.
  destruct (ax (rank_vertex t r)) as [s|[]], (dg (rank_vertex t r)) as [u|[]]; cbn in p,q; cbn.
  - exact (p,q^).
  - exact (p,p).
  - exact (q^,q^).
  - exact (n 1 1,n 1 1).
Defined.
Definition simplex := Join Unit (Join Unit Unit).
Definition simplex_map (t:flag_triangle C) : simplex -> Join Bool (Join I0 P) :=
  functor_join (const (which_n t)) (functor_join (const (which_i t)) (const (which_d t))).
Definition read_label (z:labels) : Join Bool (Join I0 P) :=
  match z with inl b=>joinl b | inr (inl u)=>joinr (joinl u) | inr (inr v)=>joinr (joinr v) end.
Local Definition lift_label (t:flag_triangle C) (c:labels) (p:allowed t c) :
  {w:simplex & simplex_map t w=read_label c}.
Proof.
  destruct c as [b|[s|u]].
  - exists (joinl tt). exact (ap joinl p^).
  - exists (joinr (joinl tt)). exact (ap (fun x:I0 => @joinr Bool (Join I0 P) (@joinl I0 P x)) p^).
  - exists (joinr (joinr tt)). exact (ap (fun x:P => @joinr Bool (Join I0 P) (@joinr I0 P x)) p^).
Defined.
Definition triangle_carrier (t:flag_triangle C) (r:rank) :=
  (lift_label t _ (fst (triangle_labels t r)),lift_label t _ (snd (triangle_labels t r))).
End Triangle.
Definition simplex_contracts `{Funext} : Contr simplex := _.
End CapFlagCarriers.
