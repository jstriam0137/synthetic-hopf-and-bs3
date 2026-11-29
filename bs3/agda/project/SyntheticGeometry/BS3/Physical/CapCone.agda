{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CapCone where

-- Normalize the actual cap-gluing equivalence to its constructor map.
-- The comparison to the existing chart is an explicit homotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.CapGluing as G

private
  variable ℓ ℓY : Level

module Family {S Q : Type ℓ} (X : S → Type ℓ) (inside : (s : S) → Q → X s) where
  module Caps = G.Families X inside using (Glued; edge₀; edge₁; equator; region; from-region; contract-caps)
  cone : Caps.Glued → Jn.join S Q
  cone (P.inl q) = Jn.inr q
  cone (P.inr (s , x)) = Jn.inl s
  cone (P.push (s , q) i) = Jn.push s q (~ i)

  private
    swap : P.Pushout (snd {A = S} {B = λ _ → Q}) fst → Jn.join S Q
    swap = Jn.joinPushout≃join S Q .fst ∘ P.symPushout snd fst .fst

  normalization : (c : (s : S) → isContr (X s)) (z : Caps.Glued)
    → Caps.contract-caps c .fst z ≡ cone z
  normalization c (P.inl q) = refl
  normalization c (P.inr (s , x)) = refl
  normalization c (P.push (s , q) i) j =
    swap (doubleCompPath-filler refl (P.push (s , q)) refl (~ j) i)

  equivalence : ((s : S) → isContr (X s)) → Caps.Glued ≃ Jn.join S Q
  equivalence c = cone , subst isEquiv (funExt (normalization c)) (Caps.contract-caps c .snd)

  module Comparison {Y : Type ℓY} (post : Jn.join S Q → Y) (f : Caps.Glued → Y)
    (angular : (q : Q) → f (Caps.equator q) ≡ post (Jn.inr q))
    (radius : (s : S) (x : X s) → f (Caps.region s x) ≡ post (Jn.inl s))
    (meridian : (s : S) (q : Q) → cong f (Caps.from-region s q) ∙ radius s (inside s q)
      ≡ angular q ∙ cong post (sym (Jn.push s q))) where
    compare : (z : Caps.Glued) → f z ≡ post (cone z)
    compare (P.inl q) = angular q
    compare (P.inr (s , x)) = radius s x
    compare (P.push (s , q) i) j = compPath→Square (meridian s q) i j

    compare-existing : (c : (s : S) → isContr (X s)) (z : Caps.Glued)
      → f z ≡ post (Caps.contract-caps c .fst z)
    compare-existing c z = compare z ∙ cong post (sym (normalization c z))
    equator-beta : (c : (s : S) → isContr (X s)) (q : Q)
      → compare-existing c (Caps.equator q) ≡ angular q
    equator-beta c q = sym (rUnit (angular q))

module Extend {S Q : Type ℓ} (X : S → Type ℓ) (inside : (s : S) → Q → X s)
  (A B : S → Type ℓ) (f : (s : S) → A s → X s) (g : (s : S) → A s → B s) where
  module Extension = G.Extend X inside A B f g
    using (Extended; Expanded; inside; forward; extend-caps; module New)
  module Old = Family X inside using (cone)
  module New = Family Extension.Expanded Extension.inside using (cone; equivalence)

  outer-cone : Extension.Extended → Jn.join S Q
  outer-cone (P.inl x) = Old.cone x
  outer-cone (P.inr (s , b)) = Jn.inl s
  outer-cone (P.push (s , a) i) = Jn.inl s

  outer-normalization : (z : Extension.Extended) → New.cone (Extension.forward z) ≡ outer-cone z
  outer-normalization (P.inl (P.inl q)) = refl
  outer-normalization (P.inl (P.inr (s , x))) = refl
  outer-normalization (P.inl (P.push (s , q) i)) = refl
  outer-normalization (P.inr (s , b)) = refl
  outer-normalization (P.push (s , a) i) = refl

  equivalence : ((s : S) → isContr (Extension.Expanded s)) → Extension.Extended ≃ Jn.join S Q
  equivalence c = outer-cone , subst isEquiv (funExt outer-normalization)
    (compEquiv Extension.extend-caps (New.equivalence c) .snd)
