Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle Finite.
From HoTT.Spaces.Finite Require Import Fin.
Require Import TorsorInduction SignedFlags EquatorPolygon PolygonSemicircles PolygonWalkWeight FinitePolygon.
Require DiagonalPolygonPeriod.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonCircle.
Module OA := OctahedralAction.OctahedralAction.
Module W := PolygonTurns.PolygonTurns.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition state := (Bool*(OA.axis*Bool))%type.
Local Definition turn (p:W.D.oriented) (x:state) : state :=
  (negb (fst x),(W.hex_axis p (W.hex_axis p (fst (snd x))),
       if fst x then negb (snd (snd x)) else snd (snd x))).
Local Definition entry (p:W.D.oriented) (x:state) (i:Fin 12) :=
  polygon_node_after (turn p) (fin_to_nat i) x.
Local Fixpoint index_search (n:nat) (test:nat->Bool) : nat :=
  match n with O=>O | S k=>if test (S k) then S k else index_search k test end.
Local Definition rank (p:W.D.oriented) (x y:state) : Fin 12 :=
  BinaryOctahedral.BinaryOctahedral.literal 11 (index_search 11 (fun n=>BinaryOctahedral.BinaryOctahedral.eqb (polygon_node_after (turn p) n x) y)).
Local Definition for_states (f:state->Bool) :=
  BinaryOctahedral.BinaryOctahedral.all_fin 3 (fun j=>andb (andb (f (true,(j,true))) (f (true,(j,false))))
                            (andb (f (false,(j,true))) (f (false,(j,false))))).
Local Definition states_sound (f:state->Bool) (h:for_states f=true) (s:state) : f s=true.
Proof.
  destruct s as [b [j c]]. pose (p:=BinaryOctahedral.BinaryOctahedral.both_true _ _ (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3 _ h j)).
  destruct b,c; first [exact (fst (BinaryOctahedral.BinaryOctahedral.both_true _ _ (fst p)))|exact (snd (BinaryOctahedral.BinaryOctahedral.both_true _ _ (fst p)))|
    exact (fst (BinaryOctahedral.BinaryOctahedral.both_true _ _ (snd p)))|exact (snd (BinaryOctahedral.BinaryOctahedral.both_true _ _ (snd p)))].
Defined.
Local Ltac table p x := destruct p as [j [|]]; OA.enumerate_by W.M.all_diag_sound j;
  OA.enumerate_by states_sound x.
Local Definition rank_entry p x (i:Fin 12) : rank p x (entry p x i)=i.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 12) i. table p x; reflexivity. Qed.
Local Definition entry_rank p x (y:state) : entry p x (rank p x y)=y.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by states_sound y. table p x; reflexivity. Qed.
Local Definition successor p x (i:Fin 12) : entry p x (fsucc_mod i)=turn p (entry p x i).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 12) i. table p x; reflexivity. Qed.

Local Opaque rank.
Section Orbit.
Context {X:Type} (p:W.D.oriented) (key:X->state) (inj:forall x y,key x=key y->x=y)
  (next:X->X) (step:forall x,key (next x)=turn p (key x)) (anchor:X).
Local Definition iter_key (n:nat) (x:X) :
  key (polygon_node_after next n x)=polygon_node_after (turn p) n (key x).
Proof. revert x. induction n as [|n IH]. 1: reflexivity. intro x.
  exact (IH (next x) @ ap (polygon_node_after (turn p) n) (step x)).
Defined.
Local Definition chart : Fin 12 <~> X.
Proof.
  refine (equiv_adjointify (fun i:Fin 12=>polygon_node_after next (fin_to_nat i) anchor)
    (fun x=>rank p (key anchor) (key x)) _ _).
  - intro x. apply inj. exact (iter_key _ anchor @ entry_rank p (key anchor) (key x)).
  - intro i. exact (ap (rank p (key anchor)) (iter_key (fin_to_nat i) anchor) @ rank_entry p (key anchor) i).
Defined.
Local Definition chart_step (i:Fin 12) : chart (fsucc_mod i)=next (chart i).
Proof. apply inj. exact (iter_key _ anchor @ successor p (key anchor) i @
  ap (turn p) (iter_key _ anchor)^ @ (step (chart i))^). Defined.
Local Definition orbit_circle : Circle <~> Coeq idmap next :=
  equiv_functor_coeq' (f:=idmap) (g:=@fsucc_mod 12) (f':=idmap) (g':=next)
    chart chart (fun _=>idpath) chart_step oE finite_perimeter_equiv 11.
End Orbit.

Import DiagonalPolygonPeriod.DiagonalPolygonPeriod.
Section Marked.
Context `{Univalence} (T:W.R.base) (d:W.M.diagonals T) (s:W.D.poles T d) (t:T.1.1).
Local Existing Instance W.D.finite_axes.
Local Existing Instance W.D.finite_poles.
Local Notation I := (W.R.axes T).
Local Notation Sides := (W.D.poles T d).
Local Notation C := (hex_corners (W.D.others_exist T) (W.R.signs T) (W.D.side_at T d)).
Local Notation E := (hex_sides (W.D.axes_inhabited T) (W.R.signs T) (W.D.side_at T d)).
Local Notation ck := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s).
Local Notation ek := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.side_key T d s).
Local Notation ebool := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.center_bit T d s s).
Local Notation coord := (equiv_functor_prod' (W.axis_chart T t) ebool).
Local Notation next := (polygon_next (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d)
  (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d)
  (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_outgoing T d s)).
Local Definition key (x:C + E) : state :=
  match x with inl v=>(true,coord (ck v)) | inr u=>(false,coord (ek u)) end.
Local Definition inject (x y:C + E) (h:key x=key y) : x=y.
Proof.
  destruct x as [x|x], y as [y|y]; try solve [discriminate (ap fst h)].
  - apply (ap inl), (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_injective T d s).
    exact (equiv_inj coord (ap snd h)).
  - apply (ap inr), (DiagonalPolygonPeriod.DiagonalPolygonPeriod.side_injective T d s).
    exact (equiv_inj coord (ap snd h)).
Defined.
Local Definition step_key (x:C + E) : key (next x)=turn (s.1.1 t) (key x).
Proof.
  destruct x as [v|u].
  - refine (ap (fun k=> (false,coord k)) (DiagonalPolygonPeriod.DiagonalPolygonPeriod.forward_key T d s v) @ _).
    apply path_prod; [reflexivity|]. apply path_prod; [reflexivity|]. apply eisretr.
  - exact (ap (fun k=> (true,coord k)) (DiagonalPolygonPeriod.DiagonalPolygonPeriod.finish_key T d s u)).
Defined.
Local Notation opp := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite T d s).
Local Definition witness_face : E.
Proof.
  pose (m := (W.axis_chart T t)^-1 OA.x_axis).
  pose (n := W.axis_cycle T s.1 m).
  pose (decI := @decidablepaths_finite _ I (W.D.finite_axes T)).
  pose (color := fun k:I => if @dec _ (@dec_paths _ decI k m) then s else opp s).
  pose (f := fun k:I => (W.D.orientation_at_vertex T d k)^-1 (color k)).
  exists f. apply (DiagonalPolygonOrientation.DiagonalPolygonOrientation.mixed _ _)^-1.
  intros [b h]. pose proof ((eisretr (W.D.orientation_at_vertex T d m) (color m))^ @ h m
    @ (h n)^ @ eisretr (W.D.orientation_at_vertex T d n) (color n)) as z.
  change (color m=color n) in z. unfold color in z.
  destruct (@dec _ (@dec_paths _ decI m m)) as [a|a],
    (@dec _ (@dec_paths _ decI n m)) as [c|c]; try contradiction (a 1); try contradiction (W.cycle_free T s.1 m c).
  apply (not_fixed_negb (ebool s)). exact ((eisretr ebool _)^ @ ap ebool z^).
Defined.
Definition based_hexagon_circle : Circle <~> polygon_incidence_graph
  (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d)
  (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d) :=
  DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_directed T d s
    oE orbit_circle (s.1.1 t) key inject next step_key (inr witness_face).
End Marked.
End HexagonCircle.
