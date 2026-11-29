(** Coherent sections on a bounded family of cells. All incidences
    and all matching data live in ordinary Book HoTT types.
    A membership certificate records the raw predicate at every face.
    Thus extending a certificate pointwise commutes judgmentally with
    evaluating it at a face. *)
From HoTT Require Import Basics Types Homotopy.Join.Core.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

From SyntheticHopf Require Import Cochains.CochainMatching.

Definition pair_naturality {A B X Y} (f:A->X) (g:B->Y) (R:X->Y->Type)
  (w:forall a b,R (f a) (g b)) {a a' b b'} (p:a=a') (q:b=b') :
  transport_two R (ap f p) (ap g q) (w a b)=w a' b'.
Proof. destruct p,q. reflexivity. Defined.

Definition diagonal_naturality {X} (R:X->X->Type) (w:forall x,R x x)
  {x y:X} (p:x=y) : transport_two R p p (w x)=w y.
Proof. destruct p. reflexivity. Defined.

Local Definition forall_matching `{Funext} {C} {J M:C->Type}
  (F:forall p,J p->M p->Type) (W:forall p h u,F p h u->Type)
  (each:forall p h u,Contr {v:F p h u & W p h u v}) :
  Contr {s:forall p h u,F p h u & forall p h u,W p h u (s p h u)}.
Proof.
  refine (@contr_equiv' (forall p h u,{v:F p h u & W p h u v}) _ _ _).
  - snapply equiv_adjointify.
    + intro s. exact (fun p h u=>(s p h u).1; fun p h u=>(s p h u).2).
    + intros s p h u. exact (s.1 p h u;s.2 p h u).
    + reflexivity.
    + reflexivity.
Defined.

Section Sieve.
  Context {Cell:Type} (proper inclusive : Cell->Cell->Type)
    (weaken:forall p q,proper p q->inclusive p q) (rank:Cell->nat).
  Local Notation Reg := (Cell -> Type).
  Definition certificate (U:Reg) (p:Cell) := forall q, inclusive q p -> U q.
  Definition proper_region (p:Cell) : Reg := fun q=>proper q p.
  Definition include_faces {U:Reg} {p:Cell} (u:certificate U p) (q:Cell)
    (h:proper q p) : U q := u q (weaken q p h).
  Definition map_certificate {U V:Reg} (j:forall q,U q->V q) {p:Cell}
    (u:certificate U p) : certificate V p := fun q h=>j q (u q h).
  Local Notation bd := proper_region.

  Definition cochain0 (U:Reg) (X:Type) := Unit.
  Definition res0 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain0 V X) : cochain0 U X := tt.
  Definition const0 (U:Reg) {X} (x:X) : cochain0 U X := tt.
  Definition post0 {A B} (U:Reg) (f:A->B) (s:cochain0 U A) : cochain0 U B := tt.
  Definition rel0 {A B} (U:Reg) (R:A->B->Type) (s:cochain0 U A) (t:cochain0 U B) := Unit.
  Definition rr0 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain0 V A} {t:cochain0 V B} (w:rel0 V R s t)
    : rel0 U R (res0 j s) (res0 j t) := tt.
  Definition rc0 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel0 U R (const0 U a) (const0 U b) := tt.
  Definition reflexive0 {A} (U:Reg) (s:cochain0 U A) : rel0 U paths s s := tt.
  Definition binary0 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain0 U A) (t:cochain0 U B)
    : rel0 U R (post0 U f s) (post0 U g t) := tt.

  Definition cochain1 (U:Reg) (X:Type) :=
    {s:cochain0 U X &
      forall p,rank p=0%nat -> forall u:certificate U p,
        {x:X & res0 (include_faces u) s = const0 (bd p) x}}.
  Definition res1 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain1 V X)
    : cochain1 U X := (res0 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const1 (U:Reg) {X} (x:X) : cochain1 U X :=
    (const0 U x; fun p h u=>@exist X
      (fun y=>const0 (bd p) x=const0 (bd p) y) x idpath).
  Definition post1 {A B} (U:Reg) (f:A->B) (s:cochain1 U A) : cochain1 U B :=
    (post0 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post0 (bd p) f) v.2)).
  Definition rel1 {A B} (U:Reg) (R:A->B->Type) (s:cochain1 U A) (t:cochain1 U B) :=
    {v:rel0 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel0 (bd p) R) a.2 b.2
          (@rr0 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc0 (bd p) R w}}.
  Definition rr1 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain1 V A} {t:cochain1 V B} (w:rel1 V R s t)
    : rel1 U R (res1 j s) (res1 j t) :=
    (@rr0 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc1 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel1 U R (const1 U a) (const1 U b) :=
    (rc0 U R w;fun p h u=>@exist (R a b) (fun v => rc0 (bd p) R w=rc0 (bd p) R v) w idpath).
  Definition reflexive1 {A} (U:Reg) (s:cochain1 U A) : rel1 U paths s s :=
    (reflexive0 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel0 (bd p) paths) (reflexive0 (bd p)) v.2)).
  Definition binary1 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain1 U A) (t:cochain1 U B)
    : rel1 U R (post1 U f s) (post1 U g t) :=
    (binary0 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post0 (bd p) f) (post0 (bd p) g)
        (rel0 (bd p) R) (binary0 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain2 (U:Reg) (X:Type) :=
    {s:cochain1 U X &
      forall p,rank p=1%nat -> forall u:certificate U p,
        {x:X & res1 (include_faces u) s = const1 (bd p) x}}.
  Definition res2 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain2 V X)
    : cochain2 U X := (res1 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const2 (U:Reg) {X} (x:X) : cochain2 U X :=
    (const1 U x; fun p h u=>@exist X
      (fun y=>const1 (bd p) x=const1 (bd p) y) x idpath).
  Definition post2 {A B} (U:Reg) (f:A->B) (s:cochain2 U A) : cochain2 U B :=
    (post1 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post1 (bd p) f) v.2)).
  Definition rel2 {A B} (U:Reg) (R:A->B->Type) (s:cochain2 U A) (t:cochain2 U B) :=
    {v:rel1 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel1 (bd p) R) a.2 b.2
          (@rr1 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc1 (bd p) R w}}.
  Definition rr2 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain2 V A} {t:cochain2 V B} (w:rel2 V R s t)
    : rel2 U R (res2 j s) (res2 j t) :=
    (@rr1 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc2 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel2 U R (const2 U a) (const2 U b) :=
    (rc1 U R w;fun p h u=>@exist (R a b) (fun v => rc1 (bd p) R w=rc1 (bd p) R v) w idpath).
  Definition reflexive2 {A} (U:Reg) (s:cochain2 U A) : rel2 U paths s s :=
    (reflexive1 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel1 (bd p) paths) (reflexive1 (bd p)) v.2)).
  Definition binary2 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain2 U A) (t:cochain2 U B)
    : rel2 U R (post2 U f s) (post2 U g t) :=
    (binary1 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post1 (bd p) f) (post1 (bd p) g)
        (rel1 (bd p) R) (binary1 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain3 (U:Reg) (X:Type) :=
    {s:cochain2 U X &
      forall p,rank p=2%nat -> forall u:certificate U p,
        {x:X & res2 (include_faces u) s = const2 (bd p) x}}.
  Definition res3 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain3 V X)
    : cochain3 U X := (res2 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const3 (U:Reg) {X} (x:X) : cochain3 U X :=
    (const2 U x; fun p h u=>@exist X
      (fun y=>const2 (bd p) x=const2 (bd p) y) x idpath).
  Definition post3 {A B} (U:Reg) (f:A->B) (s:cochain3 U A) : cochain3 U B :=
    (post2 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post2 (bd p) f) v.2)).
  Definition rel3 {A B} (U:Reg) (R:A->B->Type) (s:cochain3 U A) (t:cochain3 U B) :=
    {v:rel2 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel2 (bd p) R) a.2 b.2
          (@rr2 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc2 (bd p) R w}}.
  Definition rr3 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain3 V A} {t:cochain3 V B} (w:rel3 V R s t)
    : rel3 U R (res3 j s) (res3 j t) :=
    (@rr2 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc3 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel3 U R (const3 U a) (const3 U b) :=
    (rc2 U R w;fun p h u=>@exist (R a b) (fun v => rc2 (bd p) R w=rc2 (bd p) R v) w idpath).
  Definition reflexive3 {A} (U:Reg) (s:cochain3 U A) : rel3 U paths s s :=
    (reflexive2 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel2 (bd p) paths) (reflexive2 (bd p)) v.2)).
  Definition binary3 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain3 U A) (t:cochain3 U B)
    : rel3 U R (post3 U f s) (post3 U g t) :=
    (binary2 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post2 (bd p) f) (post2 (bd p) g)
        (rel2 (bd p) R) (binary2 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain4 (U:Reg) (X:Type) :=
    {s:cochain3 U X &
      forall p,rank p=3%nat -> forall u:certificate U p,
        {x:X & res3 (include_faces u) s = const3 (bd p) x}}.
  Definition res4 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain4 V X)
    : cochain4 U X := (res3 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const4 (U:Reg) {X} (x:X) : cochain4 U X :=
    (const3 U x; fun p h u=>@exist X
      (fun y=>const3 (bd p) x=const3 (bd p) y) x idpath).
  Definition post4 {A B} (U:Reg) (f:A->B) (s:cochain4 U A) : cochain4 U B :=
    (post3 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post3 (bd p) f) v.2)).
  Definition rel4 {A B} (U:Reg) (R:A->B->Type) (s:cochain4 U A) (t:cochain4 U B) :=
    {v:rel3 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel3 (bd p) R) a.2 b.2
          (@rr3 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc3 (bd p) R w}}.
  Definition rr4 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain4 V A} {t:cochain4 V B} (w:rel4 V R s t)
    : rel4 U R (res4 j s) (res4 j t) :=
    (@rr3 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc4 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel4 U R (const4 U a) (const4 U b) :=
    (rc3 U R w;fun p h u=>@exist (R a b) (fun v => rc3 (bd p) R w=rc3 (bd p) R v) w idpath).
  Definition reflexive4 {A} (U:Reg) (s:cochain4 U A) : rel4 U paths s s :=
    (reflexive3 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel3 (bd p) paths) (reflexive3 (bd p)) v.2)).
  Definition binary4 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain4 U A) (t:cochain4 U B)
    : rel4 U R (post4 U f s) (post4 U g t) :=
    (binary3 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post3 (bd p) f) (post3 (bd p) g)
        (rel3 (bd p) R) (binary3 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain5 (U:Reg) (X:Type) :=
    {s:cochain4 U X &
      forall p,rank p=4%nat -> forall u:certificate U p,
        {x:X & res4 (include_faces u) s = const4 (bd p) x}}.
  Definition res5 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain5 V X)
    : cochain5 U X := (res4 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const5 (U:Reg) {X} (x:X) : cochain5 U X :=
    (const4 U x; fun p h u=>@exist X
      (fun y=>const4 (bd p) x=const4 (bd p) y) x idpath).
  Definition post5 {A B} (U:Reg) (f:A->B) (s:cochain5 U A) : cochain5 U B :=
    (post4 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post4 (bd p) f) v.2)).
  Definition rel5 {A B} (U:Reg) (R:A->B->Type) (s:cochain5 U A) (t:cochain5 U B) :=
    {v:rel4 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel4 (bd p) R) a.2 b.2
          (@rr4 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc4 (bd p) R w}}.
  Definition rr5 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain5 V A} {t:cochain5 V B} (w:rel5 V R s t)
    : rel5 U R (res5 j s) (res5 j t) :=
    (@rr4 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc5 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel5 U R (const5 U a) (const5 U b) :=
    (rc4 U R w;fun p h u=>@exist (R a b) (fun v => rc4 (bd p) R w=rc4 (bd p) R v) w idpath).
  Definition reflexive5 {A} (U:Reg) (s:cochain5 U A) : rel5 U paths s s :=
    (reflexive4 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel4 (bd p) paths) (reflexive4 (bd p)) v.2)).
  Definition binary5 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain5 U A) (t:cochain5 U B)
    : rel5 U R (post5 U f s) (post5 U g t) :=
    (binary4 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post4 (bd p) f) (post4 (bd p) g)
        (rel4 (bd p) R) (binary4 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain6 (U:Reg) (X:Type) :=
    {s:cochain5 U X &
      forall p,rank p=5%nat -> forall u:certificate U p,
        {x:X & res5 (include_faces u) s = const5 (bd p) x}}.
  Definition res6 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain6 V X)
    : cochain6 U X := (res5 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const6 (U:Reg) {X} (x:X) : cochain6 U X :=
    (const5 U x; fun p h u=>@exist X
      (fun y=>const5 (bd p) x=const5 (bd p) y) x idpath).
  Definition post6 {A B} (U:Reg) (f:A->B) (s:cochain6 U A) : cochain6 U B :=
    (post5 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post5 (bd p) f) v.2)).
  Definition rel6 {A B} (U:Reg) (R:A->B->Type) (s:cochain6 U A) (t:cochain6 U B) :=
    {v:rel5 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel5 (bd p) R) a.2 b.2
          (@rr5 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc5 (bd p) R w}}.
  Definition rr6 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain6 V A} {t:cochain6 V B} (w:rel6 V R s t)
    : rel6 U R (res6 j s) (res6 j t) :=
    (@rr5 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc6 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel6 U R (const6 U a) (const6 U b) :=
    (rc5 U R w;fun p h u=>@exist (R a b) (fun v => rc5 (bd p) R w=rc5 (bd p) R v) w idpath).
  Definition reflexive6 {A} (U:Reg) (s:cochain6 U A) : rel6 U paths s s :=
    (reflexive5 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel5 (bd p) paths) (reflexive5 (bd p)) v.2)).
  Definition binary6 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain6 U A) (t:cochain6 U B)
    : rel6 U R (post6 U f s) (post6 U g t) :=
    (binary5 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post5 (bd p) f) (post5 (bd p) g)
        (rel5 (bd p) R) (binary5 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain7 (U:Reg) (X:Type) :=
    {s:cochain6 U X &
      forall p,rank p=6%nat -> forall u:certificate U p,
        {x:X & res6 (include_faces u) s = const6 (bd p) x}}.
  Definition res7 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain7 V X)
    : cochain7 U X := (res6 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const7 (U:Reg) {X} (x:X) : cochain7 U X :=
    (const6 U x; fun p h u=>@exist X
      (fun y=>const6 (bd p) x=const6 (bd p) y) x idpath).
  Definition post7 {A B} (U:Reg) (f:A->B) (s:cochain7 U A) : cochain7 U B :=
    (post6 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post6 (bd p) f) v.2)).
  Definition rel7 {A B} (U:Reg) (R:A->B->Type) (s:cochain7 U A) (t:cochain7 U B) :=
    {v:rel6 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel6 (bd p) R) a.2 b.2
          (@rr6 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc6 (bd p) R w}}.
  Definition rr7 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain7 V A} {t:cochain7 V B} (w:rel7 V R s t)
    : rel7 U R (res7 j s) (res7 j t) :=
    (@rr6 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc7 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel7 U R (const7 U a) (const7 U b) :=
    (rc6 U R w;fun p h u=>@exist (R a b) (fun v => rc6 (bd p) R w=rc6 (bd p) R v) w idpath).
  Definition reflexive7 {A} (U:Reg) (s:cochain7 U A) : rel7 U paths s s :=
    (reflexive6 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel6 (bd p) paths) (reflexive6 (bd p)) v.2)).
  Definition binary7 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain7 U A) (t:cochain7 U B)
    : rel7 U R (post7 U f s) (post7 U g t) :=
    (binary6 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post6 (bd p) f) (post6 (bd p) g)
        (rel6 (bd p) R) (binary6 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain8 (U:Reg) (X:Type) :=
    {s:cochain7 U X &
      forall p,rank p=7%nat -> forall u:certificate U p,
        {x:X & res7 (include_faces u) s = const7 (bd p) x}}.
  Definition res8 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain8 V X)
    : cochain8 U X := (res7 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const8 (U:Reg) {X} (x:X) : cochain8 U X :=
    (const7 U x; fun p h u=>@exist X
      (fun y=>const7 (bd p) x=const7 (bd p) y) x idpath).
  Definition post8 {A B} (U:Reg) (f:A->B) (s:cochain8 U A) : cochain8 U B :=
    (post7 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post7 (bd p) f) v.2)).
  Definition rel8 {A B} (U:Reg) (R:A->B->Type) (s:cochain8 U A) (t:cochain8 U B) :=
    {v:rel7 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel7 (bd p) R) a.2 b.2
          (@rr7 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc7 (bd p) R w}}.
  Definition rr8 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain8 V A} {t:cochain8 V B} (w:rel8 V R s t)
    : rel8 U R (res8 j s) (res8 j t) :=
    (@rr7 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc8 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel8 U R (const8 U a) (const8 U b) :=
    (rc7 U R w;fun p h u=>@exist (R a b) (fun v => rc7 (bd p) R w=rc7 (bd p) R v) w idpath).
  Definition reflexive8 {A} (U:Reg) (s:cochain8 U A) : rel8 U paths s s :=
    (reflexive7 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel7 (bd p) paths) (reflexive7 (bd p)) v.2)).
  Definition binary8 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain8 U A) (t:cochain8 U B)
    : rel8 U R (post8 U f s) (post8 U g t) :=
    (binary7 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post7 (bd p) f) (post7 (bd p) g)
        (rel7 (bd p) R) (binary7 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain9 (U:Reg) (X:Type) :=
    {s:cochain8 U X &
      forall p,rank p=8%nat -> forall u:certificate U p,
        {x:X & res8 (include_faces u) s = const8 (bd p) x}}.
  Definition res9 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain9 V X)
    : cochain9 U X := (res8 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const9 (U:Reg) {X} (x:X) : cochain9 U X :=
    (const8 U x; fun p h u=>@exist X
      (fun y=>const8 (bd p) x=const8 (bd p) y) x idpath).
  Definition post9 {A B} (U:Reg) (f:A->B) (s:cochain9 U A) : cochain9 U B :=
    (post8 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post8 (bd p) f) v.2)).
  Definition rel9 {A B} (U:Reg) (R:A->B->Type) (s:cochain9 U A) (t:cochain9 U B) :=
    {v:rel8 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel8 (bd p) R) a.2 b.2
          (@rr8 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc8 (bd p) R w}}.
  Definition rr9 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain9 V A} {t:cochain9 V B} (w:rel9 V R s t)
    : rel9 U R (res9 j s) (res9 j t) :=
    (@rr8 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc9 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel9 U R (const9 U a) (const9 U b) :=
    (rc8 U R w;fun p h u=>@exist (R a b) (fun v => rc8 (bd p) R w=rc8 (bd p) R v) w idpath).
  Definition reflexive9 {A} (U:Reg) (s:cochain9 U A) : rel9 U paths s s :=
    (reflexive8 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel8 (bd p) paths) (reflexive8 (bd p)) v.2)).
  Definition binary9 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain9 U A) (t:cochain9 U B)
    : rel9 U R (post9 U f s) (post9 U g t) :=
    (binary8 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post8 (bd p) f) (post8 (bd p) g)
        (rel8 (bd p) R) (binary8 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Definition cochain10 (U:Reg) (X:Type) :=
    {s:cochain9 U X &
      forall p,rank p=9%nat -> forall u:certificate U p,
        {x:X & res9 (include_faces u) s = const9 (bd p) x}}.
  Definition res10 {U V:Reg} (j:forall q,U q->V q) {X} (s:cochain10 V X)
    : cochain10 U X := (res9 j s.1; fun p h u=>s.2 p h (map_certificate j u)).
  Definition const10 (U:Reg) {X} (x:X) : cochain10 U X :=
    (const9 U x; fun p h u=>@exist X
      (fun y=>const9 (bd p) x=const9 (bd p) y) x idpath).
  Definition post10 {A B} (U:Reg) (f:A->B) (s:cochain10 U A) : cochain10 U B :=
    (post9 U f s.1; fun p h u=>let v:=s.2 p h u in (f v.1;ap (post9 (bd p) f) v.2)).
  Definition rel10 {A B} (U:Reg) (R:A->B->Type) (s:cochain10 U A) (t:cochain10 U B) :=
    {v:rel9 U R s.1 t.1 &
      forall p h (u:certificate U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel9 (bd p) R) a.2 b.2
          (@rr9 A B (bd p) U (include_faces u) R s.1 t.1 v)=rc9 (bd p) R w}}.
  Definition rr10 {A B} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type}
    {s:cochain10 V A} {t:cochain10 V B} (w:rel10 V R s t)
    : rel10 U R (res10 j s) (res10 j t) :=
    (@rr9 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate j u)).
  Definition rc10 {A B} (U:Reg) (R:A->B->Type) {a b} (w:R a b)
    : rel10 U R (const10 U a) (const10 U b) :=
    (rc9 U R w;fun p h u=>@exist (R a b) (fun v => rc9 (bd p) R w=rc9 (bd p) R v) w idpath).
  Definition reflexive10 {A} (U:Reg) (s:cochain10 U A) : rel10 U paths s s :=
    (reflexive9 U s.1;fun p h u=>let v:=s.2 p h u in
      (idpath;diagonal_naturality (rel9 (bd p) paths) (reflexive9 (bd p)) v.2)).
  Definition binary10 {A B X Y} (U:Reg) (f:A->X) (g:B->Y) (R:X->Y->Type)
    (w:forall a b,R (f a) (g b)) (s:cochain10 U A) (t:cochain10 U B)
    : rel10 U R (post10 U f s) (post10 U g t) :=
    (binary9 U f g R w s.1 t.1;fun p h u=>let a:=s.2 p h u in let b:=t.2 p h u in
      (w a.1 b.1;@pair_naturality _ _ _ _ (post9 (bd p) f) (post9 (bd p) g)
        (rel9 (bd p) R) (binary9 (bd p) f g R w) _ _ _ _ a.2 b.2)).

  Section Functionality.
    Context `{Funext} {A B:Type} (R:A->B->Type)
      (unique:forall a,Contr {b:B & R a b}).
    Definition functional0 (U:Reg) (s:cochain0 U A) :
      Contr {t:cochain0 U B & rel0 U R s t} := _.

    Definition functional1 (U:Reg) (s:cochain1 U A) :
      Contr {t:cochain1 U B & rel1 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain0 U B) p (h:rank p=0%nat) (u:certificate U p)=>
        {b:B & res0 (include_faces u) t=const0 (bd p) b}).
      pose (W:=fun t (v:rel0 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel0 (bd p) R) (f p h u).2 b.2
          (@rr0 A B (bd p) U (include_faces u) R s t v)=@rc0 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel0 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional0 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel0 (bd p) R) (f p h u).2
        (@rr0 A B (bd p) U (include_faces u) R s t v) (@const0 (bd p) B)
        (fun b w=>@rc0 A B (bd p) R _ b w)
        (unique _) (functional0 (bd p) _)).
    Qed.

    Definition functional2 (U:Reg) (s:cochain2 U A) :
      Contr {t:cochain2 U B & rel2 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain1 U B) p (h:rank p=1%nat) (u:certificate U p)=>
        {b:B & res1 (include_faces u) t=const1 (bd p) b}).
      pose (W:=fun t (v:rel1 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel1 (bd p) R) (f p h u).2 b.2
          (@rr1 A B (bd p) U (include_faces u) R s t v)=@rc1 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel1 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional1 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel1 (bd p) R) (f p h u).2
        (@rr1 A B (bd p) U (include_faces u) R s t v) (@const1 (bd p) B)
        (fun b w=>@rc1 A B (bd p) R _ b w)
        (unique _) (functional1 (bd p) _)).
    Qed.

    Definition functional3 (U:Reg) (s:cochain3 U A) :
      Contr {t:cochain3 U B & rel3 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain2 U B) p (h:rank p=2%nat) (u:certificate U p)=>
        {b:B & res2 (include_faces u) t=const2 (bd p) b}).
      pose (W:=fun t (v:rel2 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel2 (bd p) R) (f p h u).2 b.2
          (@rr2 A B (bd p) U (include_faces u) R s t v)=@rc2 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel2 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional2 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel2 (bd p) R) (f p h u).2
        (@rr2 A B (bd p) U (include_faces u) R s t v) (@const2 (bd p) B)
        (fun b w=>@rc2 A B (bd p) R _ b w)
        (unique _) (functional2 (bd p) _)).
    Qed.

    Definition functional4 (U:Reg) (s:cochain4 U A) :
      Contr {t:cochain4 U B & rel4 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain3 U B) p (h:rank p=3%nat) (u:certificate U p)=>
        {b:B & res3 (include_faces u) t=const3 (bd p) b}).
      pose (W:=fun t (v:rel3 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel3 (bd p) R) (f p h u).2 b.2
          (@rr3 A B (bd p) U (include_faces u) R s t v)=@rc3 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel3 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional3 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel3 (bd p) R) (f p h u).2
        (@rr3 A B (bd p) U (include_faces u) R s t v) (@const3 (bd p) B)
        (fun b w=>@rc3 A B (bd p) R _ b w)
        (unique _) (functional3 (bd p) _)).
    Qed.

    Definition functional5 (U:Reg) (s:cochain5 U A) :
      Contr {t:cochain5 U B & rel5 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain4 U B) p (h:rank p=4%nat) (u:certificate U p)=>
        {b:B & res4 (include_faces u) t=const4 (bd p) b}).
      pose (W:=fun t (v:rel4 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel4 (bd p) R) (f p h u).2 b.2
          (@rr4 A B (bd p) U (include_faces u) R s t v)=@rc4 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel4 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional4 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel4 (bd p) R) (f p h u).2
        (@rr4 A B (bd p) U (include_faces u) R s t v) (@const4 (bd p) B)
        (fun b w=>@rc4 A B (bd p) R _ b w)
        (unique _) (functional4 (bd p) _)).
    Qed.

    Definition functional6 (U:Reg) (s:cochain6 U A) :
      Contr {t:cochain6 U B & rel6 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain5 U B) p (h:rank p=5%nat) (u:certificate U p)=>
        {b:B & res5 (include_faces u) t=const5 (bd p) b}).
      pose (W:=fun t (v:rel5 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel5 (bd p) R) (f p h u).2 b.2
          (@rr5 A B (bd p) U (include_faces u) R s t v)=@rc5 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel5 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional5 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel5 (bd p) R) (f p h u).2
        (@rr5 A B (bd p) U (include_faces u) R s t v) (@const5 (bd p) B)
        (fun b w=>@rc5 A B (bd p) R _ b w)
        (unique _) (functional5 (bd p) _)).
    Qed.

    Definition functional7 (U:Reg) (s:cochain7 U A) :
      Contr {t:cochain7 U B & rel7 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain6 U B) p (h:rank p=6%nat) (u:certificate U p)=>
        {b:B & res6 (include_faces u) t=const6 (bd p) b}).
      pose (W:=fun t (v:rel6 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel6 (bd p) R) (f p h u).2 b.2
          (@rr6 A B (bd p) U (include_faces u) R s t v)=@rc6 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel6 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional6 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel6 (bd p) R) (f p h u).2
        (@rr6 A B (bd p) U (include_faces u) R s t v) (@const6 (bd p) B)
        (fun b w=>@rc6 A B (bd p) R _ b w)
        (unique _) (functional6 (bd p) _)).
    Qed.

    Definition functional8 (U:Reg) (s:cochain8 U A) :
      Contr {t:cochain8 U B & rel8 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain7 U B) p (h:rank p=7%nat) (u:certificate U p)=>
        {b:B & res7 (include_faces u) t=const7 (bd p) b}).
      pose (W:=fun t (v:rel7 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel7 (bd p) R) (f p h u).2 b.2
          (@rr7 A B (bd p) U (include_faces u) R s t v)=@rc7 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel7 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional7 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel7 (bd p) R) (f p h u).2
        (@rr7 A B (bd p) U (include_faces u) R s t v) (@const7 (bd p) B)
        (fun b w=>@rc7 A B (bd p) R _ b w)
        (unique _) (functional7 (bd p) _)).
    Qed.

    Definition functional9 (U:Reg) (s:cochain9 U A) :
      Contr {t:cochain9 U B & rel9 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain8 U B) p (h:rank p=8%nat) (u:certificate U p)=>
        {b:B & res8 (include_faces u) t=const8 (bd p) b}).
      pose (W:=fun t (v:rel8 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel8 (bd p) R) (f p h u).2 b.2
          (@rr8 A B (bd p) U (include_faces u) R s t v)=@rc8 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel8 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional8 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel8 (bd p) R) (f p h u).2
        (@rr8 A B (bd p) U (include_faces u) R s t v) (@const8 (bd p) B)
        (fun b w=>@rc8 A B (bd p) R _ b w)
        (unique _) (functional8 (bd p) _)).
    Qed.

    Definition functional10 (U:Reg) (s:cochain10 U A) :
      Contr {t:cochain10 U B & rel10 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain9 U B) p (h:rank p=9%nat) (u:certificate U p)=>
        {b:B & res9 (include_faces u) t=const9 (bd p) b}).
      pose (W:=fun t (v:rel9 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel9 (bd p) R) (f p h u).2 b.2
          (@rr9 A B (bd p) U (include_faces u) R s t v)=@rc9 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel9 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional9 U s) _).
      intros t v. apply (forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel9 (bd p) R) (f p h u).2
        (@rr9 A B (bd p) U (include_faces u) R s t v) (@const9 (bd p) B)
        (fun b w=>@rc9 A B (bd p) R _ b w)
        (unique _) (functional9 (bd p) _)).
    Qed.

  End Functionality.

  Definition join_matching `{Funext} {A B} (U:Reg) (s:cochain10 U A) (t:cochain10 U B) :
    post10 U (@joinl A B) s=post10 U (@joinr A B) t.
  Proof.
    set (l:=post10 U (@joinl A B) s).
    set (r:=post10 U (@joinr A B) t).
    exact (ap pr1 (@path_contr _ (functional10 paths (fun a=>contr_basedpaths a) U l)
      (l;reflexive10 U l) (r;binary10 U joinl joinr paths (@jglue A B) s t))).
  Defined.
End Sieve.
