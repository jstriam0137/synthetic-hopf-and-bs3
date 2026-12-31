{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SecondaryReduction where

-- If the intermediate letter has a compatible contraction,
-- the secondary difference is itself a first square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdem using (E)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
import FirstSquareAt as First
import FirstSquareCore as Core
import SqFreeLoops
import EMTrackClass
module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k

module A = First.At 57
private module B = First.At 58 using (comparison; first; zero-at)
private module C = First.Pair 57 using (on-integral; twice)

unit = A.zero-at
apply : {x : E 60} → x ≡ 0ₖ 60 → B.first x ≡ 0ₖ 61
apply q = cong B.first q ∙ B.zero-at
long : {u : E 60} {x : E 59} → u ≡ A.first x → B.first u ≡ 0ₖ 61
long {x = x} p = cong B.first p ∙ C.twice x

module Compare {u : E 60} {x : E 59} (p : u ≡ A.first x) (q : u ≡ 0ₖ 60) where
  value : E 60
  value = Δ.δ 59 (long {u} {x} p) (apply q)
  short : {z : E 59} → x ≡ z → A.first z ≡ 0ₖ 60 → E 59
  short r v = Δ.δ 58 (p ∙ cong A.first r ∙ v) q
  private
    abstract
      reached : {z : E 59} (r : x ≡ z) (v : A.first z ≡ 0ₖ 60) →
          C.twice z ≡ apply v → C.twice x ≡ apply (cong A.first r ∙ v)
      reached {z} r = J (λ z r → (v : A.first z ≡ 0ₖ 60) →
          C.twice z ≡ apply v → C.twice x ≡ apply (cong A.first r ∙ v))
        (λ v e → e ∙ cong apply (lUnit v)) r

      extend : (v : A.first x ≡ 0ₖ 60) → C.twice x ≡ apply v →
        long {u} {x} p ≡ apply (p ∙ v)
      extend v e = cong (cong B.first p ∙_) e ∙ assoc _ _ _
        ∙ cong (_∙ B.zero-at) (sym (cong-∙ B.first p v))

      tracks : (v : u ≡ 0ₖ 60) → Δ.δ 59 (apply v) (apply q) ≡ Sq⁺ 59 1 (Δ.δ 58 v q)
      tracks v = Δ.suffix 59 (cong B.first v) (cong B.first q) B.zero-at
        ∙ (λ i → Δ.δ 59 (cong (fst (B.comparison refl (Sq⁺∙ 60 1) refl i)) v)
            (cong (fst (B.comparison refl (Sq⁺∙ 60 1) refl i)) q))
        ∙ SqFreeLoops.At.tracks 59 1 v q

  abstract
    fold : {z : E 59} (r : x ≡ z) (v : A.first z ≡ 0ₖ 60) →
      C.twice z ≡ apply v → value ≡ Sq⁺ 59 1 (short r v)
    fold r v e = cong (λ z → Δ.δ 59 z (apply q)) (extend (cong A.first r ∙ v) (reached r v e)) ∙ tracks (p ∙ cong A.first r ∙ v)

    integral : (z : typ A.Z) (r : x ≡ A.red z) → value ≡ Sq⁺ 59 1 (short r (A.integral z))
    integral z r = fold r (A.integral z) (C.on-integral z)

    next : (v : E 58) (r : x ≡ First.At.first 56 v) →
      value ≡ Sq⁺ 59 1 (short r (First.Pair.twice 56 v))
    next v r = fold r (First.Pair.twice 56 v) (Core.coherence 56 v)
