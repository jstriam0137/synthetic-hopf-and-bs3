From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
Require Import PolygonSemicircles PolygonAdvance PolygonOpposite EquatorSignChange.
Local Open Scope path_scope.

Section Moving.
Context `{Univalence} {B:Type} (V E D:B->Type) (v:forall b,D b->V b)(e:forall b,D b->E b)
  (b:B) (q:b=b) `{IsHSet (V b),IsHSet (E b)}.
Local Definition nodes (u:B) := (V u + E u)%type.
Local Definition source (u:B)(d:D u) : nodes u := inl(v u d).
Local Definition target (u:B)(d:D u) : nodes u := inr(e u d).
Local Definition carried_inl {a c:B}(p:a=c)(x:V a) :
  transport nodes p (inl x)=inl(transport V p x).
Proof. destruct p; reflexivity. Defined.
Local Definition carried_inr {a c:B}(p:a=c)(y:E a) :
  transport nodes p (inr y)=inr(transport E p y).
Proof. destruct p; reflexivity. Defined.
Definition family_relabel : Coeq (source b) (target b) -> Coeq (source b) (target b) :=
  functor_coeq (transport D q) (transport nodes q) (transport_map source q) (transport_map target q).
Context (unique:forall a d,v b a=v b d -> e b a=e b d -> a=d)
  (out:V b + E b <~> D b) (c:forall x,v b (out(inl x))=x) (m:forall y,e b (out(inr y))=y).
Local Notation n := (polygon_next (v b) (e b) out).
Local Notation chart := (directed_incidence_chart (v b) (e b) out c m).
Context (k:nat)(p:iterate n k == transport nodes q).
Local Notation half := (directed_opposite (v b) (e b) unique out c m
    (equiv_transport V q) (equiv_transport E q) (equiv_transport D q) (transport nodes q)
    (carried_inl q) (carried_inr q) (transport_map v q) (transport_map e q)
    k p (transport_map source q) (transport_map target q)).
Definition family_opposite (z:Coeq idmap n) : chart (polygon_advance n k z)=family_relabel (chart z) := half z.
Definition family_opposite_node (x:nodes b) :
  family_opposite (coeq x)=ap chart (vertex_path n k x) @ ap coeq (p x).
Proof. apply directed_opposite_vertex. Defined.
End Moving.

Definition same_iteration {X:Type}(f g:X->X)(same:f==g)(n:nat)(x:X) :
  iterate f n x = iterate g n x.
Proof. revert x. induction n as [|n ih]; intro x; [reflexivity|].
  exact (ih (f x) @ ap (iterate g n) (same x)). Defined.
