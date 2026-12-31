{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43AlignedDrop where

-- Drop the first square of the second summand after applying Sq¹.
-- Prescribe the homotopy at zero so that the comparison on an
-- integral input is the coherent Bockstein contraction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import PointwiseAdem using (E; add)
import EMTrackClass

private module EMTrackAlignment where
  -- Normalize a homotopy to a prescribed track at one input. The
  -- correction is the free loop with the same coordinate at every
  -- endpoint, so it requires no connectedness or basepoint choices.

  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Homotopy.EilenbergMacLane.Properties using
    (EM→ΩEM+1-gen; ΩEM+1→EM→ΩEM+1-gen)

  module Over (G : AbGroup ℓ-zero) (k : ℕ) where
    module D = EMTrackClass.At G k using (A; B; n; δ)
    open D using (n; A; B)
    module On {X : Type} {a b : X → B} (p : (x : X) → a x ≡ b x)
        (u : X) (q : a u ≡ b u) where
      aligned : (x : X) → a x ≡ b x
      aligned x = p x ∙ EM→ΩEM+1-gen n (b x) (D.δ (p u) q)
      abstract
        exact : aligned u ≡ q
        exact = cong (p u ∙_) (ΩEM+1→EM→ΩEM+1-gen n (b u) (sym (p u) ∙ q))
          ∙ assoc (p u) (sym (p u)) q ∙ cong (_∙ q) (rCancel (p u)) ∙ sym (lUnit q)

open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
import FirstSquareCore as Core
open import R43IntegralTriangles using (module D59; module D60)
import R43ThirdIntegral as Third

G = D60.first
W = D59.first
Z = D60.zero-at
private
  module A = EMTrackAlignment.Over ℤ/2 59 using (module On)
  abstract
    linear : (x y : E 60) → G (add 60 x y) ≡ add 61 (G x) (G y)
    linear x y = h (add 60 x y) ∙ Sq⁺-additive 60 1 x y ∙ sym (cong₂ (add 61) (h x) (h y))
      where
      h : (z : E 60) → G z ≡ Sq⁺ 60 1 z
      h = D60.reads refl (Sq⁺∙ 60 1) refl

    initial : (y : E 59) (x : E 60) → G (add 60 x (W y)) ≡ G x
    initial y x = linear x (W y) ∙ cong (add 61 (G x)) (Core.twice 57 y) ∙ rUnitₖ 61 _

    at-origin : (y : E 59) → G (add 60 (0ₖ 60) (W y)) ≡ 0ₖ 61
    at-origin y = cong G (lUnitₖ 60 (W y)) ∙ Core.twice 57 y
  module H (y : E 59) = A.On (initial y) (0ₖ 60) (at-origin y ∙ sym Z)

drop : (x : E 60) (y : E 59) → G (add 60 x (W y)) ≡ G x
drop x y = H.aligned y x
reduce : {x : E 60} (y : E 59) → x ≡ 0ₖ 60 → add 60 x (W y) ≡ W y
reduce y p = cong (λ z → add 60 z (W y)) p ∙ lUnitₖ 60 (W y)

abstract
  along : {x : E 60} (y : E 59) (p : x ≡ 0ₖ 60) →
    drop x y ∙ (cong G p ∙ Z) ≡ cong G (reduce y p) ∙ Core.twice 57 y
  along y p = J (λ x q → drop x y ∙ (cong G (sym q) ∙ Z) ≡
      cong G (reduce y (sym q)) ∙ Core.twice 57 y)
    (cong₂ _∙_ (H.exact y) (sym (lUnit Z))
      ∙ sym (assoc _ _ _) ∙ cong (at-origin y ∙_) (lCancel Z) ∙ sym (rUnit (at-origin y))
      ∙ cong (λ r → cong G r ∙ Core.twice 57 y) (lUnit (lUnitₖ 60 (W y)))) (sym p)
