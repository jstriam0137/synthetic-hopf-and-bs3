From HoTT Require Import Basics Types Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags AxisCharts DiagonalCharts EquatorPolygon ChartMonodromy.
Local Open Scope path_scope.

(** These rules identify sign reversal on the equatorial subdivisions
    by its action on the finite vertex and edge sets. *)
Definition transport_map {D : Type} {X Y : D -> Type} (f : forall d, X d -> Y d)
  {s t : D} (p : s=t) (x : X s) : transport Y p (f s x) = f t (transport X p x).
Proof. destruct p. reflexivity. Defined.
Definition transport_graph {D : Type} {V E : D -> Type} (f g : forall d, E d -> V d)
  {s t : D} (p : s=t) (x : Coeq (f s) (g s)) :
  transport (fun d => Coeq (f d) (g d)) p x =
  functor_coeq (transport E p) (transport V p) (transport_map f p) (transport_map g p) x.
Proof. destruct p. exact (functor_coeq_idmap x)^. Defined.
Definition subdivision_flip {D : Type} {V E C : D -> Type} (f g : forall d, E d -> V d)
  (sub : forall d, Coeq (f d) (g d) <~> C d) (s : D) (p : s=s) (x : Coeq (f s) (g s)) :
  transport C p (sub s x) =
  sub s (functor_coeq (transport E p) (transport V p) (transport_map f p) (transport_map g p) x) :=
  transport_map (fun d => sub d) p x @ ap (sub s) (transport_graph f g p x).
Section Square.
Context `{Univalence} {I : Type} `{IsHSet I, DecidablePaths I} (i : I).
Local Definition labels (z : I -> BAut Bool) (j : I) : Type := z j.
Local Definition V (z : I -> BAut Bool) := (square_corners (labels z) i + square_sides (labels z) i)%type.
Local Definition E (z : I -> BAut Bool) := square_flags (labels z) i.
Local Definition source (z : I -> BAut Bool) : E z -> V z := square_source (labels z) i.
Local Definition target (z : I -> BAut Bool) : E z -> V z := square_target (labels z) i.
Local Definition C (z : I -> BAut Bool) := axis_equator (labels z) i.
Local Definition sub (z : I -> BAut Bool) : Coeq (source z) (target z) <~> C z :=
  @axis_equator_subdivision _ I IsHSet0 H0 (labels z) (fun j => trunc_el_baut (z j)) i.
Context (L : I->Type) (h : forall i, merely (L i <~> Bool)).
Local Definition z := fun i => two_signs (L i) (h i).
Local Definition q := ChartMonodromy.coordinate_loop z.
Definition square_subdivision_reversal (x : Coeq (source z) (target z)) :
  coordinate_equator_flip i L h (sub z x) = sub z
  (functor_coeq (transport E q) (transport V q) (transport_map source q) (transport_map target q) x) :=
  @subdivision_flip _ V E C source target sub z q x.
End Square.

Section Hexagon.
Context `{Univalence} {I : Type} `{Finite I} (inh : merely I) (other : forall i, merely (other_axis I i)).
Local Notation D := (ChartMonodromy.diagram (I:=I)).
Local Notation S := ChartMonodromy.pole_set.
Local Notation L := ChartMonodromy.diagonal_signs.
Local Notation side := ChartMonodromy.side.
Local Existing Instance ChartMonodromy.sign_finite.
Local Instance set_at (d:D) (i:I) : IsHSet (L d i) := trunc_el_baut (ChartMonodromy.sign_at d i).
Local Definition Vh (d : D) := (hex_corners other (L d) (side d) + hex_sides inh (L d) (side d))%type.
Local Definition Eh (d : D) := hex_flags inh other (L d) (side d).
Local Definition srch (d : D) : Eh d -> Vh d := hex_source inh other (L d) (side d).
Local Definition tgth (d : D) : Eh d -> Vh d := hex_target inh other (L d) (side d).
Local Definition Ch (d : D) := ChartMonodromy.boundary inh other d.
Local Definition subh (d : D) : Coeq (srch d) (tgth d) <~> Ch d :=
  diagonal_equator_subdivision inh other (L d) (side d).
Definition hexagon_subdivision_reversal (d : D) (x : Coeq (srch d) (tgth d)) :
  let q := ChartMonodromy.pole_loop d in
  transport Ch q (subh d x) = subh d
  (functor_coeq (transport Eh q) (transport Vh q) (transport_map srch q) (transport_map tgth q) x) :=
  @subdivision_flip _ Vh Eh Ch srch tgth subh d (ChartMonodromy.pole_loop d) x.
End Hexagon.
