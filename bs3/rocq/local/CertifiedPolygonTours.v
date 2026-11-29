From HoTT Require Import Basics Types Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle Finite.
Require Import TorsorCoordinates TorsorInduction SignedFlags EquatorPolygon PolygonSemicircles
  PolygonWalkWeight PolygonTourSigns.
Require AxisPolygonPeriod DiagonalPolygonPeriod.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition labelled_pair `{Univalence} {S:Type} (two:merely (S <~> Bool)) (s q:S) (h:q<>s) :
  Bool <~> S.
Proof.
  refine (Build_Equiv _ _ (fun b:Bool=>if b then s else q) _).
  strip_truncations. refine (@cancelL_isequiv _ _ _ two _ _ _).
  assert (n:two q<>two s) by (intro e; exact (h (equiv_inj two e))).
  set (b:=two s) in *. set (c:=two q) in *.
  refine (@isequiv_homotopic Bool Bool (fun z:Bool=>if z then b else c) _ _ _); [|intros [];reflexivity].
  destruct b,c; try contradiction (n 1).
  - refine (isequiv_homotopic' (equiv_idmap Bool) _). intros []; reflexivity.
  - refine (isequiv_homotopic' equiv_negb _). intros []; reflexivity.
Defined.
Definition merely_polygon_corner {V E D:Type} (v:D->V) (e:D->E) (out:V + E <~> D)
  (circle:merely (Circle=polygon_incidence_graph v e :> Type)) : merely V.
Proof.
  strip_truncations. pose (f:=transport idmap circle base).
  refine (Coeq_rec (merely V) (fun z:V + E=>match z with inl x=>tr x | inr y=>tr (v (out (inr y))) end)
    (fun _ => path_ishprop _ _) f).
Defined.

Section Marked.
Context `{Univalence} {Sign V E F:Type} (v:F->V) (e:F->E) (bit:Sign->F->Bool)
  (pc:forall s x,Contr (EquatorPolygon.marked_corner v (bit s) x))
  (pm:forall s y,Contr (EquatorPolygon.marked_side e (bit s) y)).
Local Notation out s := (outgoing_from_marks v e (bit s) (pc s) (pm s)).
Local Notation c s := (outgoing_corner v e (bit s) (pc s) (pm s)).
Local Notation m s := (outgoing_side v e (bit s) (pc s) (pm s)).
Local Notation next s := (polygon_next v e (out s)).
Context (s q:Sign) (opposite:forall f,bit q f=negb (bit s f)) (k:nat)
  (x:V) (decV:DecidablePaths V).
Local Definition starts (t:Sign) (u:V) : bit t (out t (inl u))=true := snd (@center _ (pc t u)).2.
Local Definition stops (t:Sign) (y:E) : bit t (out t (inr y))=false := snd (@center _ (pm t y)).2.
Local Definition unflip {a b:Bool} (p:a=negb b) : b=negb a.
Proof. destruct a,b; try discriminate; reflexivity. Defined.
Local Notation wt := (dart_weight v (bit s) x decV).
Context (early:corners_avoid (after_side v e (out s)) x k (after_side v e (out s) x))
  (late:corners_avoid (after_side v e (out q)) x (S k) (after_side v e (out q) x)).
Definition marked_tour_certificate (circle:merely (Circle=polygon_incidence_graph v e :> Type))
   (j:V + E) (p:polygon_node_after (next s) (polygon_doubles (S k)) (inl x)=j)
   (b:polygon_node_after (next q) (polygon_doubles (S k)) (inl x)=j)
   (y:polygon_incidence_graph v e) (terminal:coeq j=y) :
  let pos := polygon_corrected_half v e (out s) (c s) (m s) _ _ _ p in
  let neg := polygon_corrected_half v e (out q) (c q) (m q) _ _ _ b in
  IsEquiv (Circle_rec (polygon_incidence_graph v e) (coeq (inl x)) ((pos @ terminal) @ (neg @ terminal)^)).
Proof.
  refine (polygon_tour_counts wt circle _ _ _ _ _ terminal _ _).
  - refine (corrected_half_weight v e (out s) (c s) (m s) wt _ _ _ p @ _).
    exact (positive_walk_count v e (bit s) (out s) x decV (c s) (starts s) (stops s) k early).
  - refine (corrected_half_weight v e (out q) (c q) (m q) wt _ _ _ b @ _).
    exact (negative_walk_count v e (bit s) (out q) x decV
      (fun y=>unflip (opposite _) @ ap negb (starts q y))
      (fun z=>unflip (opposite _) @ ap negb (stops q z)) (S k) x late).
Defined.
End Marked.

Local Definition decide_by_injection {X Y:Type} (f:X->Y) (inj:forall x y,f x=f y->x=y)
  (d:DecidablePaths Y) : DecidablePaths X.
Proof.
  intros x y. destruct (@dec _ (@dec_paths _ d (f x) (f y))) as [m|n].
  - left. exact (inj x y m).
  - right. intro p. exact (n (ap f p)).
Defined.
