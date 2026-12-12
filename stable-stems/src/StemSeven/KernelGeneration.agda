{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.KernelGeneration where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private
  module TenCycles where
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
    import StemSeven.KernelGoal as Kernel
    import StemSeven.HighRelationClosure as Relations
    import StemSeven.ExtraCycles as Extra
    import StemSeven.ExtraRelations as R
    import StemSeven.HighFirstStage as First

    module At (r : First.Stage.R.RealizationData) where
      open Kernel.At r using (module D; module C)
      private
        module A = Extra.At r using (module E; module D)
        module I = First.I using (module C)
        module B = Relations.At I.C.Cofiber First.u using (closes2; closes4; closes5)
        sq : (d i : ℕ) {x : coHomRed d ℤ/2 I.C.Cofiber} → x ≡ 0ₕ∙ d → SqRed⁺ d i x ≡ 0ₕ∙ (d + i)
        sq d i p = cong (SqRed⁺ d i) p ∙ IsGroupHom.pres1 (SqRed⁺Hom d i .snd)
      abstract
        d62 : D.differential .fst (C.value R.k62) ≡ 0ₕ∙ 30
        d62 = A.D.differential-on-expression R.k62 ∙ sq 24 6 (sq 22 2 B.closes2)

        d8 : D.differential .fst (C.value R.k8) ≡ 0ₕ∙ 30
        d8 = A.D.differential-on-expression R.k8 ∙ sq 22 8 B.closes2

        d42 : D.differential .fst (C.value R.k42) ≡ 0ₕ∙ 30
        d42 = A.D.differential-on-expression R.k42 ∙ sq 26 4 (sq 24 2 B.closes4)

        d6 : D.differential .fst (C.value R.k6) ≡ 0ₕ∙ 30
        d6 = A.D.differential-on-expression R.k6 ∙ sq 24 6 B.closes4

        d5 : D.differential .fst (C.value R.k5) ≡ 0ₕ∙ 30
        d5 = A.D.differential-on-expression R.k5 ∙ sq 25 5 B.closes5

        d2 : D.differential .fst (C.value R.k2) ≡ 0ₕ∙ 30
        d2 = A.D.differential-on-expression R.k2 ∙ sq 28 2 A.E.closes8

        d0 : D.differential .fst (C.value R.k0) ≡ 0ₕ∙ 30
        d0 = A.D.differential-on-expression R.k0 ∙ A.E.closes10

private
  module TenSection where
    -- Extend a choice of values on the degree-ten admissible words to
    -- an additive map on H̃³⁰ of the initial layer. The input group has
    -- exponent two. No enumeration of arbitrary cohomology classes is used.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Data.Bool using (Bool; true; false)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
    open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
    open import Cubical.Algebra.Group.MorphismProperties using
      (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
    import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
    import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
    import StemSeven.HighWords as H
    open import StemSeven.TenLabels using (module I; Label; K; word; read)

    private
      module B = Stable.At 19 10 (9 , refl) using (Source; reduced; reduced-word; word; module S)
      module F = Exact.Functor ℤ/2 30 using (compose; homotopy; identity)
      module A = H.Initial using (insert; module Range)
      initial = coHomRedGr 30 ℤ/2 I.C.Cofiber
      layer = A.Range.layer-cohomology-equivalence ℤ/2 30 (8 , refl)
      from-layer : AbGroupHom initial (coHomRedGr 30 ℤ/2 K)
      from-layer = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv layer)) (coHomHom∙ 30 A.insert)
      coordinates : AbGroupHom initial B.Source
      coordinates = compGroupHom from-layer (GroupEquiv→GroupHom (invGroupEquiv B.reduced))

      abstract
        retract : (x : coHomRed 30 ℤ/2 K) → from-layer .fst (coHomFun∙ 30 read x) ≡ x
        retract x = cong (from-layer .fst) (sym (F.compose I.S.layer-evaluation I.coordinate x))
          ∙ cong (coHomFun∙ 30 A.insert) (retEq (layer .fst) (coHomFun∙ 30 I.coordinate x))
          ∙ F.compose A.insert I.coordinate x
          ∙ F.homotopy (I.coordinate ∘∙ A.insert) (idfun∙ K) (λ _ → refl) x
          ∙ F.identity K x

        reads-word : (i : Label) → coordinates .fst (word i) ≡ B.S.B.B.basis i .fst true
        reads-word i = cong (GroupEquiv→GroupHom (invGroupEquiv B.reduced) .fst)
          (retract (B.word i) ∙ sym (B.reduced-word i))
          ∙ retEq (B.reduced .fst) (B.S.B.B.basis i .fst true)

    module Extend (G : AbGroup ℓ-zero) (twice : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd))
      (choice : Label → G .fst) where
      private
        module V = AbGroupStr (G .snd)
        scalar = CommRing→AbGroup BoolCR
        module S = AbGroupStr (scalar .snd)
        assign : Label → Bool → G .fst
        assign _ false = V.0g
        assign i true = choice i
        adds : (i : Label) (a b : Bool) → assign i (a S.+ b) ≡ assign i a V.+ assign i b
        adds i false false = sym (V.+IdL _)
        adds i false true = sym (V.+IdL _)
        adds i true false = sym (V.+IdR _)
        adds i true true = sym (twice (choice i))

        extend : AbGroupHom B.Source G
        extend = UP.⊕HIT→H-hom Label (λ _ → Bool) (λ _ → scalar .snd) G
          (λ i → assign i , makeIsGroupHom (adds i))

      abstract
        hom : AbGroupHom (coHomRedGr 30 ℤ/2 I.C.Cofiber) G
        hom = compGroupHom coordinates extend
        computes : (i : Label) → hom .fst (word i) ≡ choice i
        computes i = cong (extend .fst) (reads-word i)

private
  module RelationSpan where
    -- Decompose any admissible degree-ten class from the four first-layer
    -- generators. The six lifts need not themselves be cycles.
    open import Cubical.Foundations.Pointed using (Pointed₀)
    open import Cubical.Foundations.Transport using (substComposite)
    open import Cubical.Data.Nat using (ℕ; _+_; inj-m+; isSetℕ)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.List.Base using (List; []; _∷_)
    open import Cubical.Data.Sigma.Base using (_×_)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
    import HopfInvariantOne.Algebra.AdmissibleWords as Words
    import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates as Cases
    import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
    import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
    import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
    import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
    import HopfInvariantOne.SteenrodSource.TotalSquares as Total
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
    import StemSeven.HighObservationExpressions as W
    import StemSeven.HighFirstStage as First
    import StemSeven.ExpressionParity as Check
    import StemSeven.RelationTerms as Terms
    open import StemSeven.ExtraRelations

    private
      module Comparison (X : Pointed₀) (g : W.E.Generators (Real.CohomologySquares X)) where
        module R = Raw.At X using (embed; faithful; square)
        module M = Total.Construction (fst X) using (total; Sq)
        module A = Adem.Construction (fst X) using (action)
        module C = Check.At M.total A.action (Exp.At.double-zero (fst X)) using (eval; equal)
        module G = AbGroupStr (snd M.total)
        v : Fin 4 → fst M.total
        v j = fst (R.embed (First.degree j)) (g j)
        value : {n : ℕ} → W.E.Term n → coHomRed n ℤ/2 X
        value = W.E.evaluate (Real.CohomologySquares X) g

        abstract
          agree : {n : ℕ} (t : W.E.Term n) → fst (R.embed n) (value t) ≡ C.eval v t
          agree {n} W.E.zero-term = IsGroupHom.pres1 (snd (R.embed n))
          agree (W.E.generator j) = refl
          agree {n} (W.E.sum s t) = IsGroupHom.pres· (snd (R.embed n)) (value s) (value t)
            ∙ cong₂ G._+_ (agree s) (agree t)
          agree (W.E.square {m} i t) = R.square m i (value t) ∙ cong (fst (M.Sq i)) (agree t)

          equal : (s t : W.E.Term 29) → Check.Clear (W.E.sum s t) → value s ≡ value t
          equal s t p = R.faithful 29 _ _ (agree s ∙ C.equal v s t p ∙ sym (agree t))

    module At (X : Pointed₀) (g : W.E.Generators (Real.CohomologySquares X))
      (P : coHomRed 29 ℤ/2 X → Type₀)
      (plus : {x y : coHomRed 29 ℤ/2 X} → P x → P y →
        P (AbGroupStr._+_ (snd (coHomRedGr 29 ℤ/2 X)) x y))
      (hk62 : P (W.E.evaluate (Real.CohomologySquares X) g k62))
      (hk8 : P (W.E.evaluate (Real.CohomologySquares X) g k8))
      (hk42 : P (W.E.evaluate (Real.CohomologySquares X) g k42))
      (hk6 : P (W.E.evaluate (Real.CohomologySquares X) g k6))
      (hk5 : P (W.E.evaluate (Real.CohomologySquares X) g k5))
      (hk2 : P (W.E.evaluate (Real.CohomologySquares X) g k2))
      (hk0 : P (W.E.evaluate (Real.CohomologySquares X) g k0))
      (hl631 : P (W.E.evaluate (Real.CohomologySquares X) g l631))
      (hl721 : P (W.E.evaluate (Real.CohomologySquares X) g l721))
      (hl73 : P (W.E.evaluate (Real.CohomologySquares X) g l73))
      (hl82 : P (W.E.evaluate (Real.CohomologySquares X) g l82))
      (hl91 : P (W.E.evaluate (Real.CohomologySquares X) g l91))
      (hl10 : P (W.E.evaluate (Real.CohomologySquares X) g l10)) where

      private
        module C = Comparison X g
        Q : W.E.Term 29 → Type₀
        Q t = P (C.value t)
        module L = Terms.Span Q (λ {s} {t} → plus {C.value s} {C.value t})
          (λ s t p → subst P (sym (C.equal s t p)))
          hk62 hk8 hk42 hk6 hk5 hk2 hk0 hl631 hl721 hl73 hl82 hl91 hl10

        H : ℕ → Type₀
        H n = coHomRed n ℤ/2 X

        abstract
          strip : {n : ℕ} (p : 29 ≡ n) (q : n ≡ 29) (x : H 29) → subst H q (subst H p x) ≡ x
          strip p q x = sym (substComposite H p q x)
            ∙ cong (λ r → subst H r x) (isSetℕ _ _ (p ∙ q) refl) ∙ substRefl x

        Entry : Fin 4 → Words.Word → Type₀
        Entry j w = (d : ℕ) (eq : First.degree j + d ≡ 29) (p : Words.degree w ≡ d) →
          P (subst H eq (Red.At.Data.word X (First.degree j) w (g j) d p))

        All : Fin 4 → List Words.Word → Type₀
        All j [] = Unit
        All j (w ∷ ws) = Entry j w × All j ws

        select : {j : Fin 4} {w : Words.Word} {ws : List Words.Word}
          → Cases.Member w ws → All j ws → Entry j w
        select Cases.here all = fst all
        select (Cases.next member) all = select member (snd all)

        abstract
          listed1 : All (0 , tt) (Cases.candidates 9 9 18)
          listed1 =
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 20 (6 ∷ 2 ∷ 1 ∷ []) ∙ cong (20 +_) p) eq
                (C.value (W.E.square 6 (W.E.square 2 (W.E.square 1 W.e1)))))) L.at1-621) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 20 (6 ∷ 3 ∷ []) ∙ cong (20 +_) p) eq
                (C.value (W.E.square 6 (W.E.square 3 W.e1))))) L.at1-63) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 20 (7 ∷ 2 ∷ []) ∙ cong (20 +_) p) eq
                (C.value (W.E.square 7 (W.E.square 2 W.e1))))) L.at1-72) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 20 (8 ∷ 1 ∷ []) ∙ cong (20 +_) p) eq
                (C.value (W.E.square 8 (W.E.square 1 W.e1))))) L.at1-81) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 20 (9 ∷ []) ∙ cong (20 +_) p) eq
                (C.value (W.E.square 9 W.e1)))) L.at1-9) ,
            tt

          listed2 : All (1 , tt) (Cases.candidates 8 8 16)
          listed2 =
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 21 (5 ∷ 2 ∷ 1 ∷ []) ∙ cong (21 +_) p) eq
                (C.value (W.E.square 5 (W.E.square 2 (W.E.square 1 W.e2)))))) L.at2-521) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 21 (6 ∷ 2 ∷ []) ∙ cong (21 +_) p) eq
                (C.value (W.E.square 6 (W.E.square 2 W.e2))))) L.at2-62) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 21 (7 ∷ 1 ∷ []) ∙ cong (21 +_) p) eq
                (C.value (W.E.square 7 (W.E.square 1 W.e2))))) L.at2-71) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 21 (8 ∷ []) ∙ cong (21 +_) p) eq
                (C.value (W.E.square 8 W.e2)))) L.at2-8) ,
            tt

          listed4 : All (2 , tt) (Cases.candidates 6 6 12)
          listed4 =
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 23 (4 ∷ 2 ∷ []) ∙ cong (23 +_) p) eq
                (C.value (W.E.square 4 (W.E.square 2 W.e4))))) L.at4-42) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 23 (5 ∷ 1 ∷ []) ∙ cong (23 +_) p) eq
                (C.value (W.E.square 5 (W.E.square 1 W.e4))))) L.at4-51) ,
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 23 (6 ∷ []) ∙ cong (23 +_) p) eq
                (C.value (W.E.square 6 W.e4)))) L.at4-6) ,
            tt

          listed8 : All (3 , tt) (Cases.candidates 2 2 4)
          listed8 =
            (λ d eq p → subst P
              (sym (strip (Red.output-degree 27 (2 ∷ []) ∙ cong (27 +_) p) eq
                (C.value (W.E.square 2 W.e8)))) L.at8-2) ,
            tt

      abstract
        covers : (j : Fin 4) (d : ℕ) (eq : First.degree j + d ≡ 29)
          (w : Words.Word) (p : Words.degree w ≡ d) → Words.Admissible w →
          P (subst (λ n → coHomRed n ℤ/2 X) eq (Red.At.Data.word X (First.degree j) w (g j) d p))
        covers (0 , tt) d eq w p a = select {j = 0 , tt}
          (Cases.enumerates 9 w a (p ∙ inj-m+ {m = 20} {l = d} {n = 9} eq)) listed1 d eq p
        covers (1 , tt) d eq w p a = select {j = 1 , tt}
          (Cases.enumerates 8 w a (p ∙ inj-m+ {m = 21} {l = d} {n = 8} eq)) listed2 d eq p
        covers (2 , tt) d eq w p a = select {j = 2 , tt}
          (Cases.enumerates 6 w a (p ∙ inj-m+ {m = 23} {l = d} {n = 6} eq)) listed4 d eq p
        covers (3 , tt) d eq w p a = select {j = 3 , tt}
          (Cases.enumerates 2 w a (p ∙ inj-m+ {m = 27} {l = d} {n = 2} eq)) listed8 d eq p

-- For every realization, the following seven expressions span the
-- kernel of the actual first differential in degree 29. This uses
-- admissible-word independence on the target and spanning on the source.
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import StemSeven.HighFirstStage as First
import StemSeven.KernelGoal as Kernel

import StemSeven.TenLabels as Labels

import StemSeven.TenSource as Source
import StemSeven.TenTools as Tools
import StemSeven.ExtraRelations as R
import StemSeven.RemoveColumns as Correction

module At (r : First.Stage.R.RealizationData) where
  private
    open Kernel.At r using (module D; module C; H; Goal)
    module L = Labels.At r
    module Z = TenCycles.At r
    X = C.F.C.Cofiber
    module E = Tools.RedGroup X 29
    module SectionHom = TenSection.Extend H E.twice L.column
    module Remove = Correction.At H (coHomRedGr 30 ℤ/2 First.I.C.Cofiber)
      D.differential SectionHom.hom E.twice

  abstract
    covers : Goal
    covers P prop zero plus k62 k8 k42 k6 k5 k2 k0 x dx =
      T.recover x dx (Source.At.span r T.Q T.is-prop T.origin T.add All.covers x)
      where
      module T = Remove.On P prop zero plus
      module All = RelationSpan.At X C.F.layer-generator T.Q T.add
        (T.cycle {x = C.value R.k62} Z.d62 k62)
        (T.cycle {x = C.value R.k8} Z.d8 k8)
        (T.cycle {x = C.value R.k42} Z.d42 k42)
        (T.cycle {x = C.value R.k6} Z.d6 k6)
        (T.cycle {x = C.value R.k5} Z.d5 k5)
        (T.cycle {x = C.value R.k2} Z.d2 k2)
        (T.cycle {x = C.value R.k0} Z.d0 k0)
        (T.column {x = C.value R.l631} L.d631 (SectionHom.computes Labels.i631))
        (T.column {x = C.value R.l721} L.d721 (SectionHom.computes Labels.i721))
        (T.column {x = C.value R.l73} L.d73 (SectionHom.computes Labels.i73))
        (T.column {x = C.value R.l82} L.d82 (SectionHom.computes Labels.i82))
        (T.column {x = C.value R.l91} L.d91 (SectionHom.computes Labels.i91))
        (T.column {x = C.value R.l10} L.d10 (SectionHom.computes Labels.i10))
