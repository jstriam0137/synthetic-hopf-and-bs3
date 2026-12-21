{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleRelative where

-- Double a top attachment, then compare the cofibers of two
-- compatible maps into K. The relative cofiber is a twice-suspended
-- Moore space. No cohomological assumptions on B or K are needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; <→≢; suc-≤-suc; zero-≤; ≤-trans)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using
  (doubling; degree-two; all-degree-two)
open import ConeSquareTransfer using (H; Detects; EmptyAt; bottom)
import CofiberOverIdentity as Square
import HopfInvariantOne.Geometry.SuspensionCofiber as Suspension
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FourCell

private
  module Moore (n : ℕ) (u : S₊∙ (2 + n) →∙ S₊∙ (2 + n))
    (p : degree (2 + n) (fst u) ≡ pos 2) where
    C = PointedArrow.Cofiber u
    off = Sphere.Initial.other-degree (suc n)
    abstract
      gap : (d : ℕ) → suc d ≤ n → EmptyAt (2 + d) C
      gap d r = FourCell.At.gap u (suc d)
        (off d (<→≢ (≤-trans (suc-≤-suc r) (1 , refl))))
        (off (suc d) (<→≢ (suc-≤-suc (suc-≤-suc r))))

      detects : Detects (2 + n) 1 C
      detects = bottom n (suc n) 1 (0 , refl) (suc-≤-suc zero-≤) u
        (off n (<→≢ (0 , refl))) (all-degree-two (suc n) (fst u) p)

two = doubling 25
private
  once = suspFun∙ (fst two)
  twice = suspFun∙ (fst once)
  d₁ = sym (degreeSusp 26 (fst two)) ∙ degree-two 25
  d₂ = sym (degreeSusp 27 (fst once)) ∙ d₁
  module M = Moore 25 once d₁
  module N = Moore 26 twice d₂
  module Σ₁ = Suspension.Construction (fst two)
  module Σ₂ = Suspension.Construction (fst once)

module At {B : Pointed₀} (w : S₊∙ 26 →∙ B) where
  private module A = Square.Along (fst (w ∘∙ two)) (fst w) (fst two) (λ _ → refl)
  a = A.map
  module W = PointedArrow w
  module W₂ = PointedArrow (w ∘∙ two)
  module Relative = PointedArrow a

  abstract
    identify : Relative.Cofiber ≡ M.C
    identify = A.identify ∙ sym (Square.path Σ₁.equivalence)

    detects₁ : Detects 27 1 Relative.Cofiber
    detects₁ = subst (Detects 27 1) (sym identify) M.detects

  module Inside {K : Pointed₀} (x : W.Cofiber →∙ K) (y : W₂.Cofiber →∙ K)
      (p : (z : typ W₂.Cofiber) → fst x (fst a z) ≡ fst y z) where
    private module G = Square.Along (fst y) (fst x) (fst a) (λ z → sym (p z))
    g = G.map
    module Result = PointedArrow g

    abstract
      comparison : Result.Cofiber ≡ N.C
      comparison = G.identify ∙ cong (λ Z → Susp∙ (typ Z)) identify ∙ sym (Square.path Σ₂.equivalence)

      gap : (d : ℕ) → suc d ≤ 26 → EmptyAt (2 + d) Result.Cofiber
      gap d r = subst (EmptyAt (2 + d)) (sym comparison) (N.gap d r)

      detects : Detects 28 1 Result.Cofiber
      detects = subst (Detects 28 1) (sym comparison) N.detects
