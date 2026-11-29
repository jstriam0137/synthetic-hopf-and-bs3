From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags DiagonalCharts ChartMonodromy EquatorSignChange EquatorPolygon EquatorPermutations.
Require AxisPolygonPeriod DiagonalPolygonPeriod.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module HexagonMonodromy.
Import DiagonalPolygonPeriod.DiagonalPolygonPeriod.
Module D := DiagonalCharts.RotatingDiagonal.
Module Negative := AxisPolygonPeriod.AxisPolygonPeriod.
Local Notation Wchart := EquatorPermutations.W.sign_chart.

(** Carry the chosen witness of finiteness along with the marked diagram.
    This computes transport in the original equator of the signed sphere. *)
Section Family.
Context `{Univalence} (T:R.base).
Local Existing Instance D.finite_axes.
Local Notation I := (R.axes T).
Local Notation data := (ChartMonodromy.diagram (I:=I)).
Local Notation pole := ChartMonodromy.pole_set.
Local Definition base := {z:data & Finite (pole z)}.
Local Definition L (b:base) (j:I) : Type := ChartMonodromy.sign_at b.1 j.
Local Definition P (b:base) : Type := pole b.1.
Local Instance finite_pole (b:base) : Finite (P b) := b.2.
Local Definition side (b:base) (i:I) : L b i -> P b := (b.1.2 i).2.
Local Notation inh := (D.axes_inhabited T).
Local Notation other := (D.others_exist T).
Local Definition corner (b:base) := hex_corners other (L b) (side b).
Local Definition face (b:base) := hex_sides inh (L b) (side b).
Local Definition flags (b:base) := hex_flags inh other (L b) (side b).
Local Definition nodes (b:base) := (corner b + face b)%type.
Local Definition source (b:base) : flags b -> nodes b := hex_source inh other (L b) (side b).
Local Definition target (b:base) : flags b -> nodes b := hex_target inh other (L b) (side b).
Local Definition boundary (b:base) := equator inh other (L b) (side b).
Local Instance set_at (b:base) (i:I) : IsHSet (L b i) := trunc_el_baut (ChartMonodromy.sign_at b.1 i).
Local Definition sub (b:base) : Coeq (source b) (target b) <~> boundary b :=
  diagonal_equator_subdivision inh other (L b) (side b).
Local Definition moved_corner {a b:base} (p:a=b) (u:corner a) :
  (transport corner p u).1 = (u.1.1;fun j=>transport (fun z=>L z j.1) p (u.1.2 j)).
Proof. destruct p. destruct u as [[j f] h]. reflexivity. Defined.
Local Definition moved_face {a b:base} (p:a=b) (u:face a) :
  (transport face p u).1 = fun j=>transport (fun z=>L z j) p (u.1 j).
Proof. destruct p. reflexivity. Defined.
Local Definition moved_flag {a b:base} (p:a=b) (u:flags a) :
  (transport flags p u).1 = ((fun j=>transport (fun z=>L z j) p (fst u.1 j)),snd u.1).
Proof. destruct p. destruct u as [[f j] h]. reflexivity. Defined.
Local Definition moved_node {a b:base} (p:a=b) (u:nodes a) :
  transport nodes p u = functor_sum (transport corner p) (transport face p) u.
Proof. destruct p,u; reflexivity. Defined.

Context (d:M.diagonals T).
Local Definition poles_are_two : merely (D.poles T d <~> Bool).
Proof. revert d. destruct T as [U e]. strip_truncations. destruct e. intro d. exact (tr (D.pole_chart d)). Defined.
Local Definition Z := two_signs (D.poles T d) poles_are_two.
Local Definition labels (i:I) := two_signs (R.signs T i) (Wchart T i).
Local Definition marked : data := (Z;fun i=>(labels i;D.orientation_at_vertex T d i)).
Local Definition b : base := (marked;D.finite_poles T d).
Local Definition q : b=b := path_sigma_hprop b b (ChartMonodromy.pole_loop marked).
Local Definition under_q : ap pr1 q = ChartMonodromy.pole_loop marked := ap_pr1_path_sigma_hprop b b _.
Local Definition sign_q (j:I) : ap (fun a:base=>ChartMonodromy.sign_at a.1 j) q = switch_path (labels j).
Proof. refine (ap_compose pr1 (fun z=>ChartMonodromy.sign_at z j) q @ _).
  rewrite under_q. exact (ChartMonodromy.loop_over_sign marked j). Defined.
Local Definition sign_moved (j:I) (s:L b j) : transport (fun z=>L z j) q s = Negative.negate_sign T j s :=
  signed_transport (fun a:base=>ChartMonodromy.sign_at a.1 j) b q (sign_q j) s
  @ EquatorPermutations.sign_swap_value T j (Wchart T j) s.
Definition equator_reversal : D.equatorial_polygon T d <~> D.equatorial_polygon T d := equiv_transport boundary q.

Context (s:D.poles T d).
Local Notation fn := (functor_sum (flip_corner T d s) (flip_side T d s)).
Local Notation ff := (flip_flag T d s).
Definition node_transport (x:nodes b) : transport nodes q x = fn x.
Proof.
  refine (moved_node q x @ _). destruct x as [c|f].
  - apply (ap inl),path_sigma_hprop. refine (moved_corner q c @ _).
    apply (ap (exist _ c.1.1)),path_forall. intro j. apply sign_moved.
  - apply (ap inr),path_sigma_hprop. refine (moved_face q f @ _).
    apply path_forall. intro j. apply sign_moved.
Defined.
Definition flag_transport (x:flags b) : transport flags q x = ff x.
Proof. apply path_sigma_hprop. refine (moved_flag q x @ _).
  apply (ap (fun f=>(f,snd x.1))),path_forall. intro j. apply sign_moved.
Defined.
Definition graph_reversal : Coeq (source b) (target b) -> Coeq (source b) (target b) :=
  functor_coeq ff fn (fun _=>1) (fun _=>1).
Definition subdivision_reversal (x:Coeq (source b) (target b)) :
  equator_reversal (sub b x) = sub b (graph_reversal x).
Proof.
  refine (subdivision_flip source target sub b q x @ ap (sub b) _).
  apply (incidence_maps_agree _ _ _ _ _ _ _ _ flag_transport node_transport).
Defined.
End Family.
End HexagonMonodromy.
