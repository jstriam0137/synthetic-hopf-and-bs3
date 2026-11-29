{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.RegionalChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCone as C
import SyntheticGeometry.BS3.Physical.EquivLift as L
open import SyntheticGeometry.BS3.Physical.EquivInduction

module Sorted {ℓ ℓY : Level} {S Q X : Type ℓ} {Y : Type ℓY}
  (B : S → Type ℓ) (i : (s : S) → Q → B s) (F : S → Type ℓ)
  (split : X ≃ G.Families.Glued B i) (local : (s : S) → F s ≃ B s)
  (include : (s : S) → F s → X)
  (region : (s : S) (z : F s) → split .fst (include s z)
    ≡ G.Families.region B i s (local s .fst z))
  (post : Jn.join S Q → Y) (f : X → Y)
  (radial : (s : S) (z : F s) → f (include s z) ≡ post (Jn.inl s)) where
  module Cone = C.Family B i using (cone; module Comparison)
  module Parts = G.Families B i using (Glued; region; equator; from-region)
  module Transfer = L.Comparison split f (post ∘ Cone.cone)
    using (observed; move; lift-comparison; at-location)

  radius : (s : S) (t : B s) → Transfer.observed (Parts.region s t) ≡ post (Jn.inl s)
  radius s = data-over (local s) (λ t → Transfer.observed (Parts.region s t) ≡ post (Jn.inl s))
    (λ z → sym (Transfer.move (include s z) (Parts.region s (local s .fst z)) (region s z)) ∙ radial s z)
  radius-beta : (s : S) (z : F s)
    → radius s (local s .fst z) ≡ sym (Transfer.move (include s z) (Parts.region s (local s .fst z)) (region s z)) ∙ radial s z
  radius-beta s = data-over-beta (local s)
    (λ t → Transfer.observed (Parts.region s t) ≡ post (Jn.inl s)) _

  module Compare
    (angular : (q : Q) → Transfer.observed (Parts.equator q) ≡ post (Jn.inr q))
    (meridian : (s : S) (q : Q) → cong Transfer.observed (Parts.from-region s q) ∙ radius s (i s q)
      ≡ angular q ∙ cong post (sym (Jn.push s q))) where
    module Local = Cone.Comparison post Transfer.observed angular radius meridian using (compare)
    on-graph : (x : X) → f x ≡ post (Cone.cone (split .fst x))
    on-graph = Transfer.lift-comparison Local.compare
    on-region : (s : S) (z : F s)
      → on-graph (include s z) ∙ cong post (cong Cone.cone (region s z)) ≡ radial s z
    on-region s z = Transfer.at-location Local.compare (include s z)
      (Parts.region s (local s .fst z)) (region s z) (radial s z) (radius-beta s z)
