From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces Require Import Spheres Finite.Fin.
Require Import FlagCells FlagDisk.
Local Open Scope path_scope.

(** The flag construction is a type family in the set of axes and the
    sign type over each axis. Its transport therefore supplies coherent
    actions of permutations of the axes and of their signs. *)
Definition other_axis (I : Type) (m : I) := { j : I & j <> m }.

Section SignedAxisFlags.
  Context (I : Type) (L : I -> Type).
  Local Definition Vertex := {i : I & L i}.
  Local Definition Edge := {m : I & forall j : other_axis I m, L j.1}.
  Local Definition Face := forall i : I, L i.
  (** Ranks 0, 1 and 2 are signed corners, edges missing one axis,
      and faces giving a sign on every axis. *)
  Local Definition incidence01 := {e : Edge & other_axis I e.1}.
  Local Definition incidence12 := (Face * I)%type.
  Local Definition incidence02 := (Face * I)%type.
  Local Definition flags := {fm : Face * I & other_axis I (snd fm)}.
  Local Definition rv := (Vertex + (Edge+Face))%type.
  Local Definition re := (incidence01 + (incidence12 + incidence02))%type.
  Local Definition edge_in_face (f : Face) (m : I) : Edge := (m; fun j => f j.1).
  Local Definition src (e : re) : rv :=
    match e with
    | inl z => inl (z.2.1; z.1.2 z.2)
    | inr (inl z) => inr (inl (edge_in_face (fst z) (snd z)))
    | inr (inr z) => inl (snd z; fst z (snd z))
    end.
  Local Definition tgt (e : re) : rv :=
    match e with
    | inl z => inr (inl z.1)
    | inr (inl z) => inr (inr (fst z))
    | inr (inr z) => inr (inr (fst z))
    end.
  Definition signed_axis_presentation : FlagPresentation :=
    Build_FlagPresentation rv re src tgt flags
      (fun t => inl (edge_in_face (fst t.1) (snd t.1); t.2))
      (fun t => inr (inl t.1)) (fun t => inr (inr (fst t.1, t.2.1)))
      (fun _ => 1) (fun _ => 1) (fun _ => 1).
  Definition signed_axis_sphere := flag_realization signed_axis_presentation.
End SignedAxisFlags.

(** Relabeling sets of vertices, edges and triangles identifies their
    presentations by univalence. Endpoint witnesses are unique for sets. *)
Local Definition presentation_path `{Univalence} (P Q : FlagPresentation)
  (v : flag_vertex P <~> flag_vertex Q)
  (e : flag_edge P <~> flag_edge Q)
  (f : flag_triangle P <~> flag_triangle Q)
  (s : v o flag_src P == flag_src Q o e)
  (t : v o flag_tgt P == flag_tgt Q o e)
  (a : e o flag_first P == flag_first Q o f)
  (b : e o flag_last P == flag_last Q o f)
  (c : e o flag_long P == flag_long Q o f)
  (hv : IsHSet (flag_vertex P)) : {p : P = Q & transport flag_triangle p == f}.
Proof.
  destruct P as [V E S T F A B C h1 h2 h3], Q as [V' E' S' T' F' A' B' C' k1 k2 k3].
  cbn in *. move v before V'. move e before E'. move f before F'.
  revert dependent V'. snapply equiv_induction. intros S' T' k1 k2 k3 s t.
  revert dependent E'. snapply equiv_induction. intros.
  revert dependent F'. snapply equiv_induction. cbn beta.
  intros A' B' C' a b c S' T' k1 k2 k3 s t.
  pose proof (path_forall A A' a) as pa. destruct pa.
  pose proof (path_forall B B' b) as pb. destruct pb.
  pose proof (path_forall C C' c) as pc. destruct pc.
  pose proof (path_forall S S' s) as ps. destruct ps.
  pose proof (path_forall T T' t) as pt. destruct pt.
  pose proof (path_ishprop h1 k1) as p1. destruct p1.
  pose proof (path_ishprop h2 k2) as p2. destruct p2.
  pose proof (path_ishprop h3 k3) as p3. destruct p3. exists 1. reflexivity.
Defined.

Inductive Axis := x0 | x1 | x2.
Local Definition three_axes : Fin 3 <~> Axis.
Proof.
  snapply equiv_adjointify.
  - intros [[[[]|[]]|[]]|[]]; [exact x0|exact x1|exact x2].
  - intros []; [exact (inl (inl (inr tt)))|exact (inl (inr tt))|exact (inr tt)].
  - intros []; reflexivity.
  - intros [[[[]|[]]|[]]|[]]; reflexivity.
Defined.
Local Instance hset_axis : IsHSet Axis := istrunc_equiv_istrunc (n:=0) (Fin 3) three_axes.
Local Definition apart_axes (a b : Axis) : Type :=
  match a,b with x0,x0 | x1,x1 | x2,x2 => Unit | _,_ => Empty end.
Local Definition discriminate_axes {a b : Axis} (p:a=b) : apart_axes a b.
Proof. destruct p, a; exact tt. Defined.

Local Definition pick_axis (m : Axis) (which : Bool) : other_axis Axis m.
Proof.
  destruct m, which.
  - exists x1. exact discriminate_axes.
  - exists x2. exact discriminate_axes.
  - exists x0. exact discriminate_axes.
  - exists x2. exact discriminate_axes.
  - exists x0. exact discriminate_axes.
  - exists x1. exact discriminate_axes.
Defined.
Local Definition axis_index (m : Axis) (j : other_axis Axis m) : Bool :=
  match m, j.1 with x0,x1 | x1,x0 | x2,x0 => true | _,_ => false end.
Local Definition enumerate_other `{Funext} (m : Axis) : Bool <~> other_axis Axis m.
Proof.
  refine (equiv_adjointify (pick_axis m) (axis_index m) _ _).
  - intros [j ne]. apply path_sigma_hprop. destruct m,j; try reflexivity; exact (Empty_rec (ne 1)).
  - intros []; destruct m; reflexivity.
Defined.

Record Bits := bits { bit0 : Bool; bit1 : Bool; bit2 : Bool }.
Local Definition paint (b : Bits) (i : Axis) : Bool :=
  match i with x0 => bit0 b | x1 => bit1 b | x2 => bit2 b end.
Local Definition pack (f:Axis -> Bool) := bits (f x0) (f x1) (f x2).
Local Definition all_paints `{Funext} : Bits <~> (Axis -> Bool).
Proof.
  refine (equiv_adjointify paint pack _ _).
  - intros f. apply path_forall. intros []; reflexivity.
  - intros []; reflexivity.
Defined.
Local Definition restriction (m:Axis) (u v : Bool) (j : other_axis Axis m) : Bool :=
  if axis_index m j then u else v.
Local Definition restriction_eta `{Funext} (m:Axis) (h : other_axis Axis m -> Bool) :
 restriction m (h (pick_axis m true)) (h (pick_axis m false)) = h.
Proof.
  apply path_forall. equiv_intro (enumerate_other m) b.
  destruct m,b; reflexivity.
Defined.

Inductive VLabel := corner (i:Axis) (b:Bool) | midpoint (m:Axis) (u v:Bool) | facepoint (f:Bits).
Inductive ELabel := corner_mid (m:Axis) (u v side:Bool) | mid_face (f:Bits) (m:Axis) | corner_face (f:Bits) (i:Axis).
Inductive FLabel := chamber (f:Bits) (m:Axis) (side:Bool).
Local Definition P0 := signed_axis_presentation Axis (fun _=>Bool).

Local Definition lv (x : VLabel) : flag_vertex P0 :=
 match x with corner i b => inl (i;b)
 | midpoint m u v => inr (inl (m;restriction m u v))
 | facepoint f => inr (inr (paint f)) end.
Local Definition lv_inv (x : flag_vertex P0) : VLabel :=
 match x with inl u => corner u.1 u.2
 | inr (inl z) => midpoint z.1 (z.2 (pick_axis z.1 true)) (z.2 (pick_axis z.1 false))
 | inr (inr f) => facepoint (pack f) end.
Local Definition lv_equiv `{Funext} : VLabel <~> flag_vertex P0.
Proof.
  refine (equiv_adjointify lv lv_inv _ _).
  - intros [[i b]|[[m h]|f]]; cbn.
    + reflexivity.
    + apply (ap (fun g => inr (inl (m;g)))). apply restriction_eta.
    + apply (ap (fun g => inr (inr g))). exact (eisretr all_paints f).
  - intros [i b|m u v|[]]; try reflexivity. destruct m; reflexivity.
Defined.

Local Definition mark (m:Axis) (h:other_axis Axis m->Bool) (j:other_axis Axis m) : flag_edge P0 := inl ((m;h);j).
Local Definition flag_mark (f: Axis->Bool) (m:Axis) (j:other_axis Axis m) : flag_triangle P0 := ((f,m);j).
Local Definition le (x:ELabel) : flag_edge P0 :=
 match x with
 | corner_mid m u v side => inl ((m;restriction m u v);pick_axis m side)
 | mid_face f m => inr (inl (paint f,m))
 | corner_face f i => inr (inr (paint f,i)) end.
Local Definition le_inv (x:flag_edge P0) : ELabel :=
 match x with
 | inl z => corner_mid z.1.1 (z.1.2 (pick_axis z.1.1 true)) (z.1.2 (pick_axis z.1.1 false)) (axis_index z.1.1 z.2)
 | inr (inl fm) => mid_face (pack (fst fm)) (snd fm)
 | inr (inr fi) => corner_face (pack (fst fi)) (snd fi) end.
Local Definition le_equiv `{Funext} : ELabel <~> flag_edge P0.
Proof.
  refine (equiv_adjointify le le_inv _ _).
  - intros [[[m h] j]|[[f m]|[f i]]].
    + change (mark m (restriction m (h (pick_axis m true)) (h (pick_axis m false))) (pick_axis m (axis_index m j)) = mark m h j).
      refine (ap (fun g => mark m g (pick_axis m (axis_index m j))) (restriction_eta m h) @ _).
      exact (ap (fun j => mark m h j) (eisretr (enumerate_other m) j)).
    + exact (ap (fun k => inr (inl (k,m))) (eisretr all_paints f)).
    + exact (ap (fun k => inr (inr (k,i))) (eisretr all_paints f)).
  - intros [m u v side|[] m|[] i]; try reflexivity. destruct m,side; reflexivity.
Defined.
Local Definition lf (x:FLabel) : flag_triangle P0 :=
 match x with chamber f m side => ((paint f,m);pick_axis m side) end.
Local Definition lf_inv (z:flag_triangle P0) : FLabel :=
 chamber (pack (fst z.1)) (snd z.1) (axis_index (snd z.1) z.2).
Local Definition lf_equiv `{Funext} : FLabel <~> flag_triangle P0.
Proof.
  refine (equiv_adjointify lf lf_inv _ _).
  - intros [[f m] j].
    refine (ap (fun k => flag_mark k m (pick_axis m (axis_index m j))) (eisretr all_paints f) @ _).
    exact (ap (fun j => flag_mark f m j) (eisretr (enumerate_other m) j)).
  - intros [[] m s]. destruct m,s; reflexivity.
Defined.

(** The following tables match the coordinate-independent signed flags
    with the explicit chamber labels in the disk contraction certificate. *)
Local Definition numbered_vertex_decode (x:UnitVertex) : VLabel :=
 match x with
 | V_v00 => corner x0 false
 | V_v01 => corner x0 true
 | V_v10 => corner x1 false
 | V_v11 => corner x1 true
 | V_v20 => corner x2 false
 | V_v21 => corner x2 true
 | V_e000 => midpoint x0 false false
 | V_e001 => midpoint x0 false true
 | V_e010 => midpoint x0 true false
 | V_e011 => midpoint x0 true true
 | V_e100 => midpoint x1 false false
 | V_e101 => midpoint x1 false true
 | V_e110 => midpoint x1 true false
 | V_e111 => midpoint x1 true true
 | V_e200 => midpoint x2 false false
 | V_e201 => midpoint x2 false true
 | V_e210 => midpoint x2 true false
 | V_e211 => midpoint x2 true true
 | V_f000 => facepoint (bits false false false)
 | V_f100 => facepoint (bits true false false)
 | V_f010 => facepoint (bits false true false)
 | V_f110 => facepoint (bits true true false)
 | V_f001 => facepoint (bits false false true)
 | V_f101 => facepoint (bits true false true)
 | V_f011 => facepoint (bits false true true)
 | V_f111 => facepoint (bits true true true)
 end.
Local Definition numbered_vertex_encode (x:VLabel) : UnitVertex :=
 match x with
 | corner x0 false => V_v00
 | corner x0 true => V_v01
 | corner x1 false => V_v10
 | corner x1 true => V_v11
 | corner x2 false => V_v20
 | corner x2 true => V_v21
 | midpoint x0 false false => V_e000
 | midpoint x0 false true => V_e001
 | midpoint x0 true false => V_e010
 | midpoint x0 true true => V_e011
 | midpoint x1 false false => V_e100
 | midpoint x1 false true => V_e101
 | midpoint x1 true false => V_e110
 | midpoint x1 true true => V_e111
 | midpoint x2 false false => V_e200
 | midpoint x2 false true => V_e201
 | midpoint x2 true false => V_e210
 | midpoint x2 true true => V_e211
 | facepoint (bits false false false) => V_f000
 | facepoint (bits true false false) => V_f100
 | facepoint (bits false true false) => V_f010
 | facepoint (bits true true false) => V_f110
 | facepoint (bits false false true) => V_f001
 | facepoint (bits true false true) => V_f101
 | facepoint (bits false true true) => V_f011
 | facepoint (bits true true true) => V_f111
 end.
Local Definition numbered_vertex_equiv : UnitVertex <~> VLabel.
Proof.
  refine (equiv_adjointify numbered_vertex_decode numbered_vertex_encode _ _).
  - intros [[] []|[] [] []|[[] [] []]]; reflexivity.
  - intros []; reflexivity.
Defined.

Local Definition numbered_edge_decode (x:UnitEdge) : ELabel :=
 match x with
 | E_a0001 => corner_mid x0 false false true
 | E_a0002 => corner_mid x0 false false false
 | E_a0011 => corner_mid x0 false true true
 | E_a0012 => corner_mid x0 false true false
 | E_a0101 => corner_mid x0 true false true
 | E_a0102 => corner_mid x0 true false false
 | E_a0111 => corner_mid x0 true true true
 | E_a0112 => corner_mid x0 true true false
 | E_a1000 => corner_mid x1 false false true
 | E_a1002 => corner_mid x1 false false false
 | E_a1010 => corner_mid x1 false true true
 | E_a1012 => corner_mid x1 false true false
 | E_a1100 => corner_mid x1 true false true
 | E_a1102 => corner_mid x1 true false false
 | E_a1110 => corner_mid x1 true true true
 | E_a1112 => corner_mid x1 true true false
 | E_a2000 => corner_mid x2 false false true
 | E_a2001 => corner_mid x2 false false false
 | E_a2010 => corner_mid x2 false true true
 | E_a2011 => corner_mid x2 false true false
 | E_a2100 => corner_mid x2 true false true
 | E_a2101 => corner_mid x2 true false false
 | E_a2110 => corner_mid x2 true true true
 | E_a2111 => corner_mid x2 true true false
 | E_b0000 => mid_face (bits false false false) x0
 | E_c0000 => corner_face (bits false false false) x0
 | E_b0001 => mid_face (bits false false false) x1
 | E_c0001 => corner_face (bits false false false) x1
 | E_b0002 => mid_face (bits false false false) x2
 | E_c0002 => corner_face (bits false false false) x2
 | E_b1000 => mid_face (bits true false false) x0
 | E_c1000 => corner_face (bits true false false) x0
 | E_b1001 => mid_face (bits true false false) x1
 | E_c1001 => corner_face (bits true false false) x1
 | E_b1002 => mid_face (bits true false false) x2
 | E_c1002 => corner_face (bits true false false) x2
 | E_b0100 => mid_face (bits false true false) x0
 | E_c0100 => corner_face (bits false true false) x0
 | E_b0101 => mid_face (bits false true false) x1
 | E_c0101 => corner_face (bits false true false) x1
 | E_b0102 => mid_face (bits false true false) x2
 | E_c0102 => corner_face (bits false true false) x2
 | E_b1100 => mid_face (bits true true false) x0
 | E_c1100 => corner_face (bits true true false) x0
 | E_b1101 => mid_face (bits true true false) x1
 | E_c1101 => corner_face (bits true true false) x1
 | E_b1102 => mid_face (bits true true false) x2
 | E_c1102 => corner_face (bits true true false) x2
 | E_b0010 => mid_face (bits false false true) x0
 | E_c0010 => corner_face (bits false false true) x0
 | E_b0011 => mid_face (bits false false true) x1
 | E_c0011 => corner_face (bits false false true) x1
 | E_b0012 => mid_face (bits false false true) x2
 | E_c0012 => corner_face (bits false false true) x2
 | E_b1010 => mid_face (bits true false true) x0
 | E_c1010 => corner_face (bits true false true) x0
 | E_b1011 => mid_face (bits true false true) x1
 | E_c1011 => corner_face (bits true false true) x1
 | E_b1012 => mid_face (bits true false true) x2
 | E_c1012 => corner_face (bits true false true) x2
 | E_b0110 => mid_face (bits false true true) x0
 | E_c0110 => corner_face (bits false true true) x0
 | E_b0111 => mid_face (bits false true true) x1
 | E_c0111 => corner_face (bits false true true) x1
 | E_b0112 => mid_face (bits false true true) x2
 | E_c0112 => corner_face (bits false true true) x2
 | E_b1110 => mid_face (bits true true true) x0
 | E_c1110 => corner_face (bits true true true) x0
 | E_b1111 => mid_face (bits true true true) x1
 | E_c1111 => corner_face (bits true true true) x1
 | E_b1112 => mid_face (bits true true true) x2
 | E_c1112 => corner_face (bits true true true) x2
 end.
Local Definition numbered_edge_encode (x:ELabel) : UnitEdge :=
 match x with
 | corner_mid x0 false false true => E_a0001
 | corner_mid x0 false false false => E_a0002
 | corner_mid x0 false true true => E_a0011
 | corner_mid x0 false true false => E_a0012
 | corner_mid x0 true false true => E_a0101
 | corner_mid x0 true false false => E_a0102
 | corner_mid x0 true true true => E_a0111
 | corner_mid x0 true true false => E_a0112
 | corner_mid x1 false false true => E_a1000
 | corner_mid x1 false false false => E_a1002
 | corner_mid x1 false true true => E_a1010
 | corner_mid x1 false true false => E_a1012
 | corner_mid x1 true false true => E_a1100
 | corner_mid x1 true false false => E_a1102
 | corner_mid x1 true true true => E_a1110
 | corner_mid x1 true true false => E_a1112
 | corner_mid x2 false false true => E_a2000
 | corner_mid x2 false false false => E_a2001
 | corner_mid x2 false true true => E_a2010
 | corner_mid x2 false true false => E_a2011
 | corner_mid x2 true false true => E_a2100
 | corner_mid x2 true false false => E_a2101
 | corner_mid x2 true true true => E_a2110
 | corner_mid x2 true true false => E_a2111
 | mid_face (bits false false false) x0 => E_b0000
 | corner_face (bits false false false) x0 => E_c0000
 | mid_face (bits false false false) x1 => E_b0001
 | corner_face (bits false false false) x1 => E_c0001
 | mid_face (bits false false false) x2 => E_b0002
 | corner_face (bits false false false) x2 => E_c0002
 | mid_face (bits true false false) x0 => E_b1000
 | corner_face (bits true false false) x0 => E_c1000
 | mid_face (bits true false false) x1 => E_b1001
 | corner_face (bits true false false) x1 => E_c1001
 | mid_face (bits true false false) x2 => E_b1002
 | corner_face (bits true false false) x2 => E_c1002
 | mid_face (bits false true false) x0 => E_b0100
 | corner_face (bits false true false) x0 => E_c0100
 | mid_face (bits false true false) x1 => E_b0101
 | corner_face (bits false true false) x1 => E_c0101
 | mid_face (bits false true false) x2 => E_b0102
 | corner_face (bits false true false) x2 => E_c0102
 | mid_face (bits true true false) x0 => E_b1100
 | corner_face (bits true true false) x0 => E_c1100
 | mid_face (bits true true false) x1 => E_b1101
 | corner_face (bits true true false) x1 => E_c1101
 | mid_face (bits true true false) x2 => E_b1102
 | corner_face (bits true true false) x2 => E_c1102
 | mid_face (bits false false true) x0 => E_b0010
 | corner_face (bits false false true) x0 => E_c0010
 | mid_face (bits false false true) x1 => E_b0011
 | corner_face (bits false false true) x1 => E_c0011
 | mid_face (bits false false true) x2 => E_b0012
 | corner_face (bits false false true) x2 => E_c0012
 | mid_face (bits true false true) x0 => E_b1010
 | corner_face (bits true false true) x0 => E_c1010
 | mid_face (bits true false true) x1 => E_b1011
 | corner_face (bits true false true) x1 => E_c1011
 | mid_face (bits true false true) x2 => E_b1012
 | corner_face (bits true false true) x2 => E_c1012
 | mid_face (bits false true true) x0 => E_b0110
 | corner_face (bits false true true) x0 => E_c0110
 | mid_face (bits false true true) x1 => E_b0111
 | corner_face (bits false true true) x1 => E_c0111
 | mid_face (bits false true true) x2 => E_b0112
 | corner_face (bits false true true) x2 => E_c0112
 | mid_face (bits true true true) x0 => E_b1110
 | corner_face (bits true true true) x0 => E_c1110
 | mid_face (bits true true true) x1 => E_b1111
 | corner_face (bits true true true) x1 => E_c1111
 | mid_face (bits true true true) x2 => E_b1112
 | corner_face (bits true true true) x2 => E_c1112
 end.
Local Definition numbered_edge_equiv : UnitEdge <~> ELabel.
Proof.
  refine (equiv_adjointify numbered_edge_decode numbered_edge_encode _ _).
  - intros [[] [] [] []|[[] [] []] []|[[] [] []] []]; reflexivity.
  - intros []; reflexivity.
Defined.

Local Definition numbered_face_decode (x:(DiskFace+Unit)) : FLabel :=
 match x with
 | inr tt => chamber (bits false false false) x0 true
 | inl F_t00002 => chamber (bits false false false) x0 false
 | inl F_t00010 => chamber (bits false false false) x1 true
 | inl F_t00012 => chamber (bits false false false) x1 false
 | inl F_t00020 => chamber (bits false false false) x2 true
 | inl F_t00021 => chamber (bits false false false) x2 false
 | inl F_t10001 => chamber (bits true false false) x0 true
 | inl F_t10002 => chamber (bits true false false) x0 false
 | inl F_t10010 => chamber (bits true false false) x1 true
 | inl F_t10012 => chamber (bits true false false) x1 false
 | inl F_t10020 => chamber (bits true false false) x2 true
 | inl F_t10021 => chamber (bits true false false) x2 false
 | inl F_t01001 => chamber (bits false true false) x0 true
 | inl F_t01002 => chamber (bits false true false) x0 false
 | inl F_t01010 => chamber (bits false true false) x1 true
 | inl F_t01012 => chamber (bits false true false) x1 false
 | inl F_t01020 => chamber (bits false true false) x2 true
 | inl F_t01021 => chamber (bits false true false) x2 false
 | inl F_t11001 => chamber (bits true true false) x0 true
 | inl F_t11002 => chamber (bits true true false) x0 false
 | inl F_t11010 => chamber (bits true true false) x1 true
 | inl F_t11012 => chamber (bits true true false) x1 false
 | inl F_t11020 => chamber (bits true true false) x2 true
 | inl F_t11021 => chamber (bits true true false) x2 false
 | inl F_t00101 => chamber (bits false false true) x0 true
 | inl F_t00102 => chamber (bits false false true) x0 false
 | inl F_t00110 => chamber (bits false false true) x1 true
 | inl F_t00112 => chamber (bits false false true) x1 false
 | inl F_t00120 => chamber (bits false false true) x2 true
 | inl F_t00121 => chamber (bits false false true) x2 false
 | inl F_t10101 => chamber (bits true false true) x0 true
 | inl F_t10102 => chamber (bits true false true) x0 false
 | inl F_t10110 => chamber (bits true false true) x1 true
 | inl F_t10112 => chamber (bits true false true) x1 false
 | inl F_t10120 => chamber (bits true false true) x2 true
 | inl F_t10121 => chamber (bits true false true) x2 false
 | inl F_t01101 => chamber (bits false true true) x0 true
 | inl F_t01102 => chamber (bits false true true) x0 false
 | inl F_t01110 => chamber (bits false true true) x1 true
 | inl F_t01112 => chamber (bits false true true) x1 false
 | inl F_t01120 => chamber (bits false true true) x2 true
 | inl F_t01121 => chamber (bits false true true) x2 false
 | inl F_t11101 => chamber (bits true true true) x0 true
 | inl F_t11102 => chamber (bits true true true) x0 false
 | inl F_t11110 => chamber (bits true true true) x1 true
 | inl F_t11112 => chamber (bits true true true) x1 false
 | inl F_t11120 => chamber (bits true true true) x2 true
 | inl F_t11121 => chamber (bits true true true) x2 false
 end.
Local Definition numbered_face_encode (x:FLabel) : (DiskFace+Unit) :=
 match x with
 | chamber (bits false false false) x0 true => inr tt
 | chamber (bits false false false) x0 false => inl F_t00002
 | chamber (bits false false false) x1 true => inl F_t00010
 | chamber (bits false false false) x1 false => inl F_t00012
 | chamber (bits false false false) x2 true => inl F_t00020
 | chamber (bits false false false) x2 false => inl F_t00021
 | chamber (bits true false false) x0 true => inl F_t10001
 | chamber (bits true false false) x0 false => inl F_t10002
 | chamber (bits true false false) x1 true => inl F_t10010
 | chamber (bits true false false) x1 false => inl F_t10012
 | chamber (bits true false false) x2 true => inl F_t10020
 | chamber (bits true false false) x2 false => inl F_t10021
 | chamber (bits false true false) x0 true => inl F_t01001
 | chamber (bits false true false) x0 false => inl F_t01002
 | chamber (bits false true false) x1 true => inl F_t01010
 | chamber (bits false true false) x1 false => inl F_t01012
 | chamber (bits false true false) x2 true => inl F_t01020
 | chamber (bits false true false) x2 false => inl F_t01021
 | chamber (bits true true false) x0 true => inl F_t11001
 | chamber (bits true true false) x0 false => inl F_t11002
 | chamber (bits true true false) x1 true => inl F_t11010
 | chamber (bits true true false) x1 false => inl F_t11012
 | chamber (bits true true false) x2 true => inl F_t11020
 | chamber (bits true true false) x2 false => inl F_t11021
 | chamber (bits false false true) x0 true => inl F_t00101
 | chamber (bits false false true) x0 false => inl F_t00102
 | chamber (bits false false true) x1 true => inl F_t00110
 | chamber (bits false false true) x1 false => inl F_t00112
 | chamber (bits false false true) x2 true => inl F_t00120
 | chamber (bits false false true) x2 false => inl F_t00121
 | chamber (bits true false true) x0 true => inl F_t10101
 | chamber (bits true false true) x0 false => inl F_t10102
 | chamber (bits true false true) x1 true => inl F_t10110
 | chamber (bits true false true) x1 false => inl F_t10112
 | chamber (bits true false true) x2 true => inl F_t10120
 | chamber (bits true false true) x2 false => inl F_t10121
 | chamber (bits false true true) x0 true => inl F_t01101
 | chamber (bits false true true) x0 false => inl F_t01102
 | chamber (bits false true true) x1 true => inl F_t01110
 | chamber (bits false true true) x1 false => inl F_t01112
 | chamber (bits false true true) x2 true => inl F_t01120
 | chamber (bits false true true) x2 false => inl F_t01121
 | chamber (bits true true true) x0 true => inl F_t11101
 | chamber (bits true true true) x0 false => inl F_t11102
 | chamber (bits true true true) x1 true => inl F_t11110
 | chamber (bits true true true) x1 false => inl F_t11112
 | chamber (bits true true true) x2 true => inl F_t11120
 | chamber (bits true true true) x2 false => inl F_t11121
 end.
Local Definition numbered_face_equiv : (DiskFace+Unit) <~> FLabel.
Proof.
  refine (equiv_adjointify numbered_face_decode numbered_face_encode _ _).
  - intros [[[] [] []] [] []]; reflexivity.
  - intros [[]|[]]; reflexivity.
Defined.

Local Definition paint_edge `{Funext} (f:Bits) (m:Axis) :
 lv (midpoint m (paint f (pick_axis m true).1) (paint f (pick_axis m false).1))
   = src Axis (fun _=>Bool) (le (mid_face f m)).
Proof. exact (ap (fun h => inr (inl (m;h))) (restriction_eta m (fun j => paint f j.1))). Defined.
Local Definition paint_incidence `{Funext} (f:Bits) (m:Axis) (s:Bool) :
 mark m (restriction m (paint f (pick_axis m true).1) (paint f (pick_axis m false).1)) (pick_axis m s)
   = flag_first P0 (lf (chamber f m s)).
Proof. exact (ap (fun h => mark m h (pick_axis m s)) (restriction_eta m (fun j => paint f j.1))). Defined.

Local Definition signed_coordinates_with_faces `{Univalence} :
  {p : full_presentation = P0 & transport flag_triangle p == lf_equiv oE numbered_face_equiv}.
Proof.
  snapply (presentation_path full_presentation P0
    (lv_equiv oE numbered_vertex_equiv) (le_equiv oE numbered_edge_equiv) (lf_equiv oE numbered_face_equiv)).
  - intros [].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (paint_edge (bits false false false) x0).
    + reflexivity.
    + exact (paint_edge (bits false false false) x1).
    + reflexivity.
    + exact (paint_edge (bits false false false) x2).
    + reflexivity.
    + exact (paint_edge (bits true false false) x0).
    + reflexivity.
    + exact (paint_edge (bits true false false) x1).
    + reflexivity.
    + exact (paint_edge (bits true false false) x2).
    + reflexivity.
    + exact (paint_edge (bits false true false) x0).
    + reflexivity.
    + exact (paint_edge (bits false true false) x1).
    + reflexivity.
    + exact (paint_edge (bits false true false) x2).
    + reflexivity.
    + exact (paint_edge (bits true true false) x0).
    + reflexivity.
    + exact (paint_edge (bits true true false) x1).
    + reflexivity.
    + exact (paint_edge (bits true true false) x2).
    + reflexivity.
    + exact (paint_edge (bits false false true) x0).
    + reflexivity.
    + exact (paint_edge (bits false false true) x1).
    + reflexivity.
    + exact (paint_edge (bits false false true) x2).
    + reflexivity.
    + exact (paint_edge (bits true false true) x0).
    + reflexivity.
    + exact (paint_edge (bits true false true) x1).
    + reflexivity.
    + exact (paint_edge (bits true false true) x2).
    + reflexivity.
    + exact (paint_edge (bits false true true) x0).
    + reflexivity.
    + exact (paint_edge (bits false true true) x1).
    + reflexivity.
    + exact (paint_edge (bits false true true) x2).
    + reflexivity.
    + exact (paint_edge (bits true true true) x0).
    + reflexivity.
    + exact (paint_edge (bits true true true) x1).
    + reflexivity.
    + exact (paint_edge (bits true true true) x2).
    + reflexivity.
  - intros []; reflexivity.
  - intros [[]|[]].
    + exact (paint_incidence (bits false false false) x0 false).
    + exact (paint_incidence (bits false false false) x1 true).
    + exact (paint_incidence (bits false false false) x1 false).
    + exact (paint_incidence (bits false false false) x2 true).
    + exact (paint_incidence (bits false false false) x2 false).
    + exact (paint_incidence (bits true false false) x0 true).
    + exact (paint_incidence (bits true false false) x0 false).
    + exact (paint_incidence (bits true false false) x1 true).
    + exact (paint_incidence (bits true false false) x1 false).
    + exact (paint_incidence (bits true false false) x2 true).
    + exact (paint_incidence (bits true false false) x2 false).
    + exact (paint_incidence (bits false true false) x0 true).
    + exact (paint_incidence (bits false true false) x0 false).
    + exact (paint_incidence (bits false true false) x1 true).
    + exact (paint_incidence (bits false true false) x1 false).
    + exact (paint_incidence (bits false true false) x2 true).
    + exact (paint_incidence (bits false true false) x2 false).
    + exact (paint_incidence (bits true true false) x0 true).
    + exact (paint_incidence (bits true true false) x0 false).
    + exact (paint_incidence (bits true true false) x1 true).
    + exact (paint_incidence (bits true true false) x1 false).
    + exact (paint_incidence (bits true true false) x2 true).
    + exact (paint_incidence (bits true true false) x2 false).
    + exact (paint_incidence (bits false false true) x0 true).
    + exact (paint_incidence (bits false false true) x0 false).
    + exact (paint_incidence (bits false false true) x1 true).
    + exact (paint_incidence (bits false false true) x1 false).
    + exact (paint_incidence (bits false false true) x2 true).
    + exact (paint_incidence (bits false false true) x2 false).
    + exact (paint_incidence (bits true false true) x0 true).
    + exact (paint_incidence (bits true false true) x0 false).
    + exact (paint_incidence (bits true false true) x1 true).
    + exact (paint_incidence (bits true false true) x1 false).
    + exact (paint_incidence (bits true false true) x2 true).
    + exact (paint_incidence (bits true false true) x2 false).
    + exact (paint_incidence (bits false true true) x0 true).
    + exact (paint_incidence (bits false true true) x0 false).
    + exact (paint_incidence (bits false true true) x1 true).
    + exact (paint_incidence (bits false true true) x1 false).
    + exact (paint_incidence (bits false true true) x2 true).
    + exact (paint_incidence (bits false true true) x2 false).
    + exact (paint_incidence (bits true true true) x0 true).
    + exact (paint_incidence (bits true true true) x0 false).
    + exact (paint_incidence (bits true true true) x1 true).
    + exact (paint_incidence (bits true true true) x1 false).
    + exact (paint_incidence (bits true true true) x2 true).
    + exact (paint_incidence (bits true true true) x2 false).
    + exact (paint_incidence (bits false false false) x0 true).
  - intros [[]|[]]; reflexivity.
  - intros [[]|[]]; reflexivity.
  - napply (istrunc_equiv_istrunc _ (lv_equiv oE numbered_vertex_equiv)^-1).
    unfold P0, signed_axis_presentation, rv, Vertex, Edge, Face, other_axis. exact _.
Defined.

Local Definition signed_presentation_coordinates `{Univalence} : full_presentation = P0 :=
  signed_coordinates_with_faces.1.

(** All 48 chambers are present in the signed-axis family. *)
Definition signed_axis_sphere_three `{Univalence} :
 signed_axis_sphere (Fin 3) (fun _=>Bool) <~> Sphere 2.
Proof.
  refine (numeric_flag_sphere oE _).
  refine (_ oE equiv_path _ _ (ap (fun I => signed_axis_sphere I (fun _=>Bool))
    (path_universe_uncurried three_axes))).
  exact (equiv_path _ _ (ap flag_realization signed_presentation_coordinates)^).
Defined.
