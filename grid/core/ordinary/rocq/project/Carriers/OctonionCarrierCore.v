(** Coherent fields and functional relations for solid carriers in dimensions ten through fourteen. *)
From HoTT Require Import Basics Types Homotopy.Join.Core.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Sieve.
  Context {Cell:Type0} (proper inclusive:Cell->Cell->Type0)
    (weaken:forall p q,proper p q->inclusive p q) (rank:Cell->nat).
  Local Notation Reg := (Cell -> Type0).
  Local Notation bd := (proper_region proper).

  Definition cochain11 (U:Reg) (X:Type0) :=
    {s:cochain10 proper inclusive weaken rank U X &
      forall p,rank p=10%nat -> forall u:certificate inclusive U p,
        {x:X & res10 proper inclusive weaken rank (include_faces proper inclusive weaken u) s = const10 proper inclusive weaken rank (bd p) x}}.
  Definition res11 {U V:Reg} (j:forall q,U q->V q) {X:Type0} (s:cochain11 V X)
    : cochain11 U X := (res10 proper inclusive weaken rank j s.1; fun p h u=>s.2 p h (map_certificate inclusive j u)).
  Definition const11 (U:Reg) {X:Type0} (x:X) : cochain11 U X :=
    (const10 proper inclusive weaken rank U x; fun p h u=>@exist X
      (fun y=>const10 proper inclusive weaken rank (bd p) x=const10 proper inclusive weaken rank (bd p) y) x idpath).
  Definition rel11 {A B:Type0} (U:Reg) (R:A->B->Type0) (s:cochain11 U A) (t:cochain11 U B) :=
    {v:rel10 proper inclusive weaken rank U R s.1 t.1 &
      forall p h (u:certificate inclusive U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel10 proper inclusive weaken rank (bd p) R) a.2 b.2
          (@rr10 Cell proper inclusive weaken rank A B (bd p) U (include_faces proper inclusive weaken u) R s.1 t.1 v)=rc10 proper inclusive weaken rank (bd p) R w}}.
  Definition rr11 {A B:Type0} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type0}
    {s:cochain11 V A} {t:cochain11 V B} (w:rel11 V R s t)
    : rel11 U R (res11 j s) (res11 j t) :=
    (@rr10 Cell proper inclusive weaken rank A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate inclusive j u)).
  Definition rc11 {A B:Type0} (U:Reg) (R:A->B->Type0) {a b} (w:R a b)
    : rel11 U R (const11 U a) (const11 U b) :=
    (rc10 proper inclusive weaken rank U R w;fun p h u=>@exist (R a b) (fun v => rc10 proper inclusive weaken rank (bd p) R w=rc10 proper inclusive weaken rank (bd p) R v) w idpath).
  Definition cochain12 (U:Reg) (X:Type0) :=
    {s:cochain11 U X &
      forall p,rank p=11%nat -> forall u:certificate inclusive U p,
        {x:X & res11 (include_faces proper inclusive weaken u) s = const11 (bd p) x}}.
  Definition res12 {U V:Reg} (j:forall q,U q->V q) {X:Type0} (s:cochain12 V X)
    : cochain12 U X := (res11 j s.1; fun p h u=>s.2 p h (map_certificate inclusive j u)).
  Definition const12 (U:Reg) {X:Type0} (x:X) : cochain12 U X :=
    (const11 U x; fun p h u=>@exist X
      (fun y=>const11 (bd p) x=const11 (bd p) y) x idpath).
  Definition rel12 {A B:Type0} (U:Reg) (R:A->B->Type0) (s:cochain12 U A) (t:cochain12 U B) :=
    {v:rel11 U R s.1 t.1 &
      forall p h (u:certificate inclusive U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel11 (bd p) R) a.2 b.2
          (@rr11 A B (bd p) U (include_faces proper inclusive weaken u) R s.1 t.1 v)=rc11 (bd p) R w}}.
  Definition rr12 {A B:Type0} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type0}
    {s:cochain12 V A} {t:cochain12 V B} (w:rel12 V R s t)
    : rel12 U R (res12 j s) (res12 j t) :=
    (@rr11 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate inclusive j u)).
  Definition rc12 {A B:Type0} (U:Reg) (R:A->B->Type0) {a b} (w:R a b)
    : rel12 U R (const12 U a) (const12 U b) :=
    (rc11 U R w;fun p h u=>@exist (R a b) (fun v => rc11 (bd p) R w=rc11 (bd p) R v) w idpath).
  Definition cochain13 (U:Reg) (X:Type0) :=
    {s:cochain12 U X &
      forall p,rank p=12%nat -> forall u:certificate inclusive U p,
        {x:X & res12 (include_faces proper inclusive weaken u) s = const12 (bd p) x}}.
  Definition res13 {U V:Reg} (j:forall q,U q->V q) {X:Type0} (s:cochain13 V X)
    : cochain13 U X := (res12 j s.1; fun p h u=>s.2 p h (map_certificate inclusive j u)).
  Definition const13 (U:Reg) {X:Type0} (x:X) : cochain13 U X :=
    (const12 U x; fun p h u=>@exist X
      (fun y=>const12 (bd p) x=const12 (bd p) y) x idpath).
  Definition rel13 {A B:Type0} (U:Reg) (R:A->B->Type0) (s:cochain13 U A) (t:cochain13 U B) :=
    {v:rel12 U R s.1 t.1 &
      forall p h (u:certificate inclusive U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel12 (bd p) R) a.2 b.2
          (@rr12 A B (bd p) U (include_faces proper inclusive weaken u) R s.1 t.1 v)=rc12 (bd p) R w}}.
  Definition rr13 {A B:Type0} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type0}
    {s:cochain13 V A} {t:cochain13 V B} (w:rel13 V R s t)
    : rel13 U R (res13 j s) (res13 j t) :=
    (@rr12 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate inclusive j u)).
  Definition rc13 {A B:Type0} (U:Reg) (R:A->B->Type0) {a b} (w:R a b)
    : rel13 U R (const13 U a) (const13 U b) :=
    (rc12 U R w;fun p h u=>@exist (R a b) (fun v => rc12 (bd p) R w=rc12 (bd p) R v) w idpath).
  Definition cochain14 (U:Reg) (X:Type0) :=
    {s:cochain13 U X &
      forall p,rank p=13%nat -> forall u:certificate inclusive U p,
        {x:X & res13 (include_faces proper inclusive weaken u) s = const13 (bd p) x}}.
  Definition res14 {U V:Reg} (j:forall q,U q->V q) {X:Type0} (s:cochain14 V X)
    : cochain14 U X := (res13 j s.1; fun p h u=>s.2 p h (map_certificate inclusive j u)).
  Definition const14 (U:Reg) {X:Type0} (x:X) : cochain14 U X :=
    (const13 U x; fun p h u=>@exist X
      (fun y=>const13 (bd p) x=const13 (bd p) y) x idpath).
  Definition rel14 {A B:Type0} (U:Reg) (R:A->B->Type0) (s:cochain14 U A) (t:cochain14 U B) :=
    {v:rel13 U R s.1 t.1 &
      forall p h (u:certificate inclusive U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel13 (bd p) R) a.2 b.2
          (@rr13 A B (bd p) U (include_faces proper inclusive weaken u) R s.1 t.1 v)=rc13 (bd p) R w}}.
  Definition rr14 {A B:Type0} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type0}
    {s:cochain14 V A} {t:cochain14 V B} (w:rel14 V R s t)
    : rel14 U R (res14 j s) (res14 j t) :=
    (@rr13 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate inclusive j u)).
  Definition rc14 {A B:Type0} (U:Reg) (R:A->B->Type0) {a b} (w:R a b)
    : rel14 U R (const14 U a) (const14 U b) :=
    (rc13 U R w;fun p h u=>@exist (R a b) (fun v => rc13 (bd p) R w=rc13 (bd p) R v) w idpath).
  Definition cochain15 (U:Reg) (X:Type0) :=
    {s:cochain14 U X &
      forall p,rank p=14%nat -> forall u:certificate inclusive U p,
        {x:X & res14 (include_faces proper inclusive weaken u) s = const14 (bd p) x}}.
  Definition res15 {U V:Reg} (j:forall q,U q->V q) {X:Type0} (s:cochain15 V X)
    : cochain15 U X := (res14 j s.1; fun p h u=>s.2 p h (map_certificate inclusive j u)).
  Definition const15 (U:Reg) {X:Type0} (x:X) : cochain15 U X :=
    (const14 U x; fun p h u=>@exist X
      (fun y=>const14 (bd p) x=const14 (bd p) y) x idpath).
  Definition rel15 {A B:Type0} (U:Reg) (R:A->B->Type0) (s:cochain15 U A) (t:cochain15 U B) :=
    {v:rel14 U R s.1 t.1 &
      forall p h (u:certificate inclusive U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (rel14 (bd p) R) a.2 b.2
          (@rr14 A B (bd p) U (include_faces proper inclusive weaken u) R s.1 t.1 v)=rc14 (bd p) R w}}.
  Definition rr15 {A B:Type0} {U V:Reg} (j:forall q,U q->V q) {R:A->B->Type0}
    {s:cochain15 V A} {t:cochain15 V B} (w:rel15 V R s t)
    : rel15 U R (res15 j s) (res15 j t) :=
    (@rr14 A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (map_certificate inclusive j u)).
  Definition rc15 {A B:Type0} (U:Reg) (R:A->B->Type0) {a b} (w:R a b)
    : rel15 U R (const15 U a) (const15 U b) :=
    (rc14 U R w;fun p h u=>@exist (R a b) (fun v => rc14 (bd p) R w=rc14 (bd p) R v) w idpath).
  Section Functionality.
    Context `{Funext} {A B:Type0} (R:A->B->Type0)
      (unique:forall a,Contr {b:B & R a b}).

    Definition functional11 (U:Reg) (s:cochain11 U A) :
      Contr {t:cochain11 U B & rel11 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain10 proper inclusive weaken rank U B) p (h:rank p=10%nat) (u:certificate inclusive U p)=>
        {b:B & res10 proper inclusive weaken rank (include_faces proper inclusive weaken u) t=const10 proper inclusive weaken rank (bd p) b}).
      pose (W:=fun t (v:rel10 proper inclusive weaken rank U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel10 proper inclusive weaken rank (bd p) R) (f p h u).2 b.2
          (@rr10 Cell proper inclusive weaken rank A B (bd p) U (include_faces proper inclusive weaken u) R s t v)=@rc10 Cell proper inclusive weaken rank A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel10 proper inclusive weaken rank U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        ((functional10 proper inclusive weaken rank R unique) U s) _).
      intros t v. apply (Cochains.GradedSections.forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel10 proper inclusive weaken rank (bd p) R) (f p h u).2
        (@rr10 Cell proper inclusive weaken rank A B (bd p) U (include_faces proper inclusive weaken u) R s t v) (@const10 Cell proper inclusive weaken rank (bd p) B)
        (fun b w=>@rc10 Cell proper inclusive weaken rank A B (bd p) R _ b w)
        (unique _) ((functional10 proper inclusive weaken rank R unique) (bd p) _)).
    Qed.

    Definition functional12 (U:Reg) (s:cochain12 U A) :
      Contr {t:cochain12 U B & rel12 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain11 U B) p (h:rank p=11%nat) (u:certificate inclusive U p)=>
        {b:B & res11 (include_faces proper inclusive weaken u) t=const11 (bd p) b}).
      pose (W:=fun t (v:rel11 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel11 (bd p) R) (f p h u).2 b.2
          (@rr11 A B (bd p) U (include_faces proper inclusive weaken u) R s t v)=@rc11 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel11 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional11 U s) _).
      intros t v. apply (Cochains.GradedSections.forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel11 (bd p) R) (f p h u).2
        (@rr11 A B (bd p) U (include_faces proper inclusive weaken u) R s t v) (@const11 (bd p) B)
        (fun b w=>@rc11 A B (bd p) R _ b w)
        (unique _) (functional11 (bd p) _)).
    Qed.

    Definition functional13 (U:Reg) (s:cochain13 U A) :
      Contr {t:cochain13 U B & rel13 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain12 U B) p (h:rank p=12%nat) (u:certificate inclusive U p)=>
        {b:B & res12 (include_faces proper inclusive weaken u) t=const12 (bd p) b}).
      pose (W:=fun t (v:rel12 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel12 (bd p) R) (f p h u).2 b.2
          (@rr12 A B (bd p) U (include_faces proper inclusive weaken u) R s t v)=@rc12 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel12 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional12 U s) _).
      intros t v. apply (Cochains.GradedSections.forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel12 (bd p) R) (f p h u).2
        (@rr12 A B (bd p) U (include_faces proper inclusive weaken u) R s t v) (@const12 (bd p) B)
        (fun b w=>@rc12 A B (bd p) R _ b w)
        (unique _) (functional12 (bd p) _)).
    Qed.

    Definition functional14 (U:Reg) (s:cochain14 U A) :
      Contr {t:cochain14 U B & rel14 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain13 U B) p (h:rank p=13%nat) (u:certificate inclusive U p)=>
        {b:B & res13 (include_faces proper inclusive weaken u) t=const13 (bd p) b}).
      pose (W:=fun t (v:rel13 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel13 (bd p) R) (f p h u).2 b.2
          (@rr13 A B (bd p) U (include_faces proper inclusive weaken u) R s t v)=@rc13 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel13 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional13 U s) _).
      intros t v. apply (Cochains.GradedSections.forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel13 (bd p) R) (f p h u).2
        (@rr13 A B (bd p) U (include_faces proper inclusive weaken u) R s t v) (@const13 (bd p) B)
        (fun b w=>@rc13 A B (bd p) R _ b w)
        (unique _) (functional13 (bd p) _)).
    Qed.

    Definition functional15 (U:Reg) (s:cochain15 U A) :
      Contr {t:cochain15 U B & rel15 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:cochain14 U B) p (h:rank p=14%nat) (u:certificate inclusive U p)=>
        {b:B & res14 (include_faces proper inclusive weaken u) t=const14 (bd p) b}).
      pose (W:=fun t (v:rel14 U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (rel14 (bd p) R) (f p h u).2 b.2
          (@rr14 A B (bd p) U (include_faces proper inclusive weaken u) R s t v)=@rc14 A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (rel14 U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (functional14 U s) _).
      intros t v. apply (Cochains.GradedSections.forall_matching (F t) (W t v)). intros p h u.
      exact (cell_functional R (rel14 (bd p) R) (f p h u).2
        (@rr14 A B (bd p) U (include_faces proper inclusive weaken u) R s t v) (@const14 (bd p) B)
        (fun b w=>@rc14 A B (bd p) R _ b w)
        (unique _) (functional14 (bd p) _)).
    Qed.

  End Functionality.

End Sieve.
