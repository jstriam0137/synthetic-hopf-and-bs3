{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Susp as S
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.LoopMultiplication as L
import ClutchBeta as Beta
import MeridianNaturality as MN
import FreeMeridian as Free
import MeridianPasting as Paste
import NormalizedAction as N

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B) (c : isConnected 2 (typ X)) where
  private
    U = typ X
    E = fst e
    t = fst E
    d = invEq E
    V = typ (Ω B)
    m = L.multiply B X e
    law = L.preserves B X e
    canonical = L.associator B X e
  module Action = N.On X B e m (L.unit-left B X e) (L.unit-right B X e) c law
  open Action using (twist; reciprocal; action)
  open Action.F using (frame; F; module Derived)
  module C = Action.F.G.CellData.C

  private
    rho : U → V
    rho w = sym (t w)
    end : (x y : U) → t (reciprocal y) ∙ rho x ≡ rho (m x y)
    end x y = cong sym (Free.change (t x) (t y) (secEq E (sym (t y))) (law x y))

    adjust : (x y : U) →
      secEq (C.fiber-coordinate S.north) (t (reciprocal y) ∙ rho x) ∙ end x y
        ≡ cong rho (twist x y)
    adjust x y = Paste.endpoint E sym
      (symDistr (t (reciprocal y)) (sym (t x))) {x = m x y}
      (cong (t x ∙_) (cong sym (secEq E (sym (t y)))) ∙ sym (law x y))

  module Edge (z : U) where
    private
      W = C.H.left z
      Y : I → Type _
      Y i = pt B ≡ t z (~ i)
      R : (i : I) → ua W i ≃ Y i
      R i = C.fiber-coordinate (S.merid z i)
      read : (x : U) → PathP Y (rho x) (rho (m z x))
      read x = Free.read (t z) (t x) (law z x)

      follow : {a b : U} → m z a ≡ b → PathP Y (rho a) (rho b)
      follow {a} h i = fst (R i) (ua-gluePath W {x = a} h i)

      abstract
        beta : (x : U) → follow {a = x} refl ≡ read x
        beta = Beta.On.beta W Y rho rho read

        -- Vary the right endpoint inside the given loop coordinate.
        along : (a : U) {v : V} (p : t z ∙ t a ≡ v) →
          follow {a = a} (cong d p) ≡ Free.read (t z) (t a) (secEq E v ∙ sym p)
        along a p = J (λ v p →
          follow {a = a} (cong d p) ≡ Free.read (t z) (t a) (secEq E v ∙ sym p))
          (beta a ∙ cong (Free.read (t z) (t a)) (rUnit (law z a))) p

    module At (x y : U) where
      private
        u = reciprocal y
        f : (b : S.Susp U) → F b → F b
        f b w = fst (frame b w) u
        h : U → U
        h = f S.north
        module Trace = MN.At W (λ i → f (S.merid z i)) x
        abstract
          trace : Derived.meridian z x u ≡ Trace.action
          trace = cong (λ p → sym (uaβ W (h x)) ∙ p ∙ cong h (uaβ W x))
            (MN.reduce F f (S.merid z) x) ∙ Trace.compute

        corrected : m z (m x y) ≡ m (m z x) y
        corrected = sym (cong (m z) (twist x y)) ∙∙ Trace.action ∙∙ twist (m z x) y

        p : PathP Y (rho (h x)) (rho (h (m z x)))
        p = follow {a = h x} Trace.action

        q : PathP Y (t u ∙ rho x) (t u ∙ rho (m z x))
        q i = t u ∙ follow {a = x} refl i

        start : (w : U) → rho (h w) ≡ t u ∙ rho w
        start w = secEq (C.fiber-coordinate S.north) (t u ∙ rho w)

        first : SquareP (λ _ i → Y i) p q (start x) (start (m z x))
        first k i = secEq (R i) (q i) k

        last : SquareP (λ _ i → Y i) p (follow {a = m x y} corrected)
          (cong rho (twist x y)) (cong rho (twist (m z x) y))
        last k i = follow {a = twist x y k}
          (doubleCompPath-filler (sym (cong (m z) (twist x y)))
            Trace.action (twist (m z x) y) k) i

        abstract
          second : Free.Center (pt B) →
            SquareP (λ _ i → Y i) q (follow {a = m x y} (canonical z x y))
              (end x y) (end (m z x) y)
          second center = transport (λ j → SquareP (λ _ i → Y i)
            (λ i → t u ∙ beta x (~ j) i)
            (along (m x y) (Free.move (t z) (t x) (t y) (law x y) (law z x)) (~ j))
            (end x y) (end (m z x) y))
            (Free.prove center (t z) (t x) (t y) (law x y) (law z x)
              (secEq E (sym (t y))) (law (m z x) y))

          lifted : Free.Center (pt B) →
            follow {a = m x y} corrected ≡ follow {a = m x y} (canonical z x y)
          lifted center =
            Paste.match Y first (second center) last (adjust x y) (adjust (m z x) y)

      abstract
        agree : Free.Center (pt B) → action z x y ≡ canonical z x y
        agree center =
          cong (λ v → sym (cong (m z) (twist x y)) ∙∙ v ∙∙ twist (m z x) y) trace
          ∙ cong (ua-ungluePath W)
            (Paste.reflect R
              (ua-gluePath W {x = m x y} corrected)
              (ua-gluePath W {x = m x y} (canonical z x y)) (lifted center))

  abstract
    agreement : isConnected 3 V → PT.∥ ((z x y : U) → action z x y ≡ canonical z x y) ∥₁
    agreement h = PT.map (λ center z x y → Edge.At.agree z x y center) (Free.center (pt B) h)
