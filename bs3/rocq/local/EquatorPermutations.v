From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags ChartMonodromy EquatorSignChange EquatorPolygon TorsorInduction.
Require AxisPolygonPeriod OctahedralFrames.
Local Open Scope path_scope.

Definition signed_transport {D : Type} `{Univalence} (U : D -> BAut Bool) (d : D) (p : d=d)
  (q : ap U p = switch_path (U d)) (s : U d) :
  transport (fun d => (U d).1) p s = signs_swap (U d) s.
Proof. refine (transport_compose (BAut_pr1 Bool) U p s @ _). rewrite q. apply transport_path_baut. Defined.
Definition fixed_point_free_swap `{Univalence} (Z : BAut Bool) (f : Z -> Z) (free : forall a, f a <> a) :
  signs_swap Z == f.
Proof.
  revert f free. baut_reduce. intros f h. unfold signs_swap. rewrite negb_baut_bool_bool_negb.
  intros [|].
  - generalize (h true). destruct (f true); intro n; [contradiction (n 1)|reflexivity].
  - generalize (h false). destruct (f false); intro n; [reflexivity|contradiction (n 1)].
Defined.
Module EquatorPermutations.
Module N := AxisPolygonPeriod.AxisPolygonPeriod.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Definition sign_swap_value `{Univalence} (T : R.base) (j : R.axes T) (h : merely (R.signs T j <~> Bool)) :
  signs_swap (two_signs (R.signs T j) h) == N.negate_sign T j.
Proof.
  apply fixed_point_free_swap. intro s. intro e. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  assert (ne : forall b : Bool, negb b <> b) by (intros [|] p; discriminate p).
  exact (ne _ (ap (fun z : R.signs T j => snd (z.1.1 t)) e)).
Defined.

Section Labels.
Context {D I : Type} (U : D -> I -> Type) (i : I).
Local Definition corners (d : D) := square_corners (U d) i.
Local Definition mids (d : D) := square_sides (U d) i.
Local Definition flags (d : D) := square_flags (U d) i.
Local Definition nodes (d : D) := (corners d + mids d)%type.
Local Definition move {d e : D} (p : d=e) (j : I) := transport (fun d => U d j) p.
Definition move_corner {d e : D} (p : d=e) (c : corners d) :
  transport corners p c = (c.1; move p c.1.1 c.2).
Proof. destruct p. destruct c. reflexivity. Defined.
Definition move_side {d e : D} (p : d=e) (s : mids d) :
  transport mids p s = fun j => move p j.1 (s j).
Proof. destruct p. reflexivity. Defined.
Definition move_flag {d e : D} (p : d=e) (z : flags d) :
  transport flags p z = ((fun j => move p j.1 (fst z j)), snd z).
Proof. destruct p. destruct z. reflexivity. Defined.
Definition move_node {d e : D} (p : d=e) (z : nodes d) :
  transport nodes p z = functor_sum (transport corners p) (transport mids p) z.
Proof. destruct p,z; reflexivity. Defined.
End Labels.

Section ActualSquare.
Context `{Univalence} (T : R.base) (i : R.axes T).
Local Definition family (z : R.axes T -> BAut Bool) (j : R.axes T) : Type := z j.
Local Definition base (j:R.axes T) := two_signs (R.signs T j) (W.sign_chart T j).
Local Definition loop := ChartMonodromy.coordinate_loop base.
Local Definition swapped (j:R.axes T) (s:R.signs T j) :
  transport (fun z => family z j) loop s = N.negate_sign T j s :=
  signed_transport (fun z => z j) base loop (apD10_path_forall _ _ _ j) s
  @ sign_swap_value T j (W.sign_chart T j) s.
Definition square_node_transport (z : nodes family i base) :
  transport (nodes family i) loop z = functor_sum (N.flip_corner T i) (N.flip_side T i) z.
Proof.
  refine (move_node family i loop z @ _). destruct z as [v|s].
  - apply (ap inl). refine (move_corner family i loop v @ _). apply (ap (exist _ v.1)).
    exact (swapped v.1.1 v.2).
  - apply (ap inr). refine (move_side family i loop s @ _). apply path_forall. intro j. apply swapped.
Defined.
Definition square_flag_transport (z : flags family i base) :
  transport (flags family i) loop z = N.flip_flag T i z.
Proof.
  refine (move_flag family i loop z @ _). apply (ap (fun f => (f,snd z))), path_forall. intro j. apply swapped.
Defined.
End ActualSquare.
End EquatorPermutations.

Definition incidence_maps_agree `{Funext} {V E X Y : Type} `{IsHSet X}
  {f g : E -> V} {l r : Y -> X}
  (s t : E -> Y) (u v : V -> X)
  (p : u o f == l o s) (q : u o g == r o s)
  (p' : v o f == l o t) (q' : v o g == r o t)
  (edges : s==t) (nodes : u==v) :
  functor_coeq s u p q == functor_coeq t v p' q'.
Proof.
  pose (e := path_forall _ _ edges). pose (k := path_forall _ _ nodes). destruct e,k.
  destruct (path_ishprop p p'), (path_ishprop q q'). reflexivity.
Defined.
