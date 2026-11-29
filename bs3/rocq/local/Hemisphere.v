From HoTT Require Import Basics Types HSet.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags FanCollapse.
Local Open Scope path_scope.

(** A rank vertex of an octahedral subdivision belongs to an open cap
    or its equator. All three axes of rotation use the same projection
    on the resulting colored chambers. *)
Definition cap_label (S : Type) := (S + Unit)%type.
Definition compatible {S} (a b : cap_label S) : Type :=
  match a, b with inl s, inl t => s=t | _, _ => Unit end.
Definition meets_cap {S} (a b c : cap_label S) : Type :=
  match a, b, c with inr _, inr _, inr _ => Empty | _, _, _ => Unit end.

Section Marked.
Context {I S : Type} {L : I -> Type} `{IsHSet S}.
Local Notation P := (signed_axis_presentation I L).
Context (label : flag_vertex P -> cap_label S).
Definition equator_nodes := {v : flag_vertex P & label v = inr tt}.
Local Definition color_at (v : flag_vertex P) (x : cap_label S) (e : label v = x) : S + equator_nodes.
Proof.
  destruct x as [s|[]]; [exact (inl s) | exact (inr (v;e))].
Defined.
Definition colored (v : flag_vertex P) := color_at v (label v) idpath.
Definition incidence (u v : equator_nodes) :=
  {e : flag_edge P & (colored (flag_src P e) = inr u) * (colored (flag_tgt P e) = inr v)}%type.
Definition equator_graph := graph incidence.
Local Definition part (a : S + equator_nodes) : cap_label S :=
  match a with inl s => inl s | inr _ => inr tt end.
Local Definition part_colored (v : flag_vertex P) : part (colored v) = label v.
Proof.
  assert (h : forall x (e : label v=x), part (color_at v x e) = x).
  { intros [s|[]] e; reflexivity. } exact (h _ idpath).
Defined.

Local Definition typed_edge (i j : S + equator_nodes) (e : flag_edge P)
  (a : colored (flag_src P e) = i) (b : colored (flag_tgt P e) = j)
  (h : compatible (part i) (part j)) : side incidence i j.
Proof.
  destruct i as [s|u], j as [t|v].
  - simpl in h. destruct h. apply at_pole.
  - apply outgoing.
  - apply incoming.
  - apply equatorial. exact (e;(a,b)).
Defined.
Local Definition typed_chamber (i j k : S + equator_nodes) (e f g : flag_edge P)
  (a : colored (flag_src P e) = i) (b : colored (flag_tgt P e) = j)
  (c : colored (flag_src P f) = j) (d : colored (flag_tgt P f) = k)
  (p : colored (flag_src P g) = i) (q : colored (flag_tgt P g) = k)
  (h : compatible (part i) (part j)) (m : compatible (part j) (part k))
  (n : compatible (part i) (part k)) (nonempty : meets_cap (part i) (part j) (part k)) :
  chamber incidence (typed_edge i j e a b h) (typed_edge j k f c d m) (typed_edge i k g p q n).
Proof.
  destruct i as [s|u], j as [t|v], k as [r|w]; cbn [part compatible meets_cap] in *.
  - destruct h, m. rewrite (path_ishprop n idpath). apply cap_point.
  - destruct h. apply cap_first.
  - destruct n. apply cap_middle.
  - apply fan_first.
  - destruct m. apply cap_last.
  - apply fan_middle.
  - apply fan_last.
  - destruct nonempty.
Defined.

Context (edge_ok : forall e : flag_edge P, compatible (label (flag_src P e)) (label (flag_tgt P e)))
  (triangle_ok : forall t : flag_triangle P, meets_cap (label (flag_src P (flag_first P t)))
    (label (flag_tgt P (flag_first P t))) (label (flag_tgt P (flag_last P t)))).
Local Definition edge_ok' (e : flag_edge P) :
  compatible (part (colored (flag_src P e))) (part (colored (flag_tgt P e))).
Proof. rewrite !part_colored. exact (edge_ok e). Defined.
Definition projection `{Funext} : signed_axis_sphere I L -> Join S equator_graph.
Proof.
  refine (@map_to_fan S equator_nodes incidence I L colored (fun e => typed_edge _ _ e idpath idpath (edge_ok' e)) _ _).
  intro t. apply typed_chamber. rewrite !part_colored. exact (triangle_ok t).
Defined.
End Marked.
