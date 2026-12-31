{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianWhitehead where

-- A natural Whitehead lift to the fibre of the suspension unit.
-- Define the contraction once on the suspension of a pointed
-- three-element set. Applying this same contraction to every pair
-- of letters avoids a coherence assumption on Eckmann–Hilton.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel; compPathR→PathP)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (EH)
import MeridianFibre

private
  cross : {X : Type₀} {x : X} → (u v : x ≡ x) → x ≡ x
  cross u v = sym u ∙ ((v ∙ u) ∙ sym v)

  abstract
    restore : {X : Type₀} {x : X} (u v : x ≡ x) →
      (v ∙ refl) ∙ (u ∙ refl) ≡ u ∙ cross u v ∙ v
    restore u v = cong₂ _∙_ (sym (rUnit v)) (sym (rUnit u))
      ∙ sym (compPathr-cancel v (v ∙ u)) ∙ sym (compPathl-cancel u _)
      ∙ cong (u ∙_) (assoc (sym u) _ v)

    mapped : {X Y : Type₀} {x : X} (f : X → Y) (u v : x ≡ x) →
      cong f (cross u v) ≡ cross (cong f u) (cong f v)
    mapped f u v = cong-∙ f (sym u) _ ∙ cong (sym (cong f u) ∙_)
      (cong-∙ f (v ∙ u) (sym v) ∙ cong (_∙ sym (cong f v)) (cong-∙ f v u))

    comm : {X : Type₀} {x y : X} (r : x ≡ y) (u v : r ≡ r) → v ∙ u ≡ u ∙ v
    comm {X} {x} = J (λ y r → (u v : r ≡ r) → v ∙ u ≡ u ∙ v)
      (λ u v → EH {A = X , x} 0 v u)

    killed : {X : Type₀} {x y : X} (r : x ≡ y) (u v : r ≡ r) → cross u v ≡ refl
    killed r u v = cong (sym u ∙_)
      (cong (_∙ sym v) (comm r u v) ∙ sym (assoc u v (sym v))
        ∙ cong (u ∙_) (rCancel v) ∙ sym (rUnit u)) ∙ lCancel u

  data Letters : Type₀ where base a b : Letters
  module T = MeridianFibre.At (Susp∙ Letters)
  l = merid a ∙ sym (merid base)
  r = merid b ∙ sym (merid base)
  w = cross l r

  abstract
    zero : cong merid w ≡ refl
    zero = mapped merid l r ∙ killed T.r (cong merid l) (cong merid r)

  cell : pt T.F ≡ pt T.F
  cell = ΣPathP (w , λ i j → zero j i)

module At (X : Pointed₀) where
  module M = MeridianFibre.At (Susp∙ (typ X))
  L = typ X
  loop : L → north {A = L} ≡ north
  loop x = merid x ∙ sym (merid (pt X))

  pair : L → L → Letters → L
  pair x y base = pt X
  pair x y a = x
  pair x y b = y

  send : (x y : L) → typ T.F → typ M.F
  send x y (z , p) = suspFun (pair x y) z , cong (cong (suspFun (suspFun (pair x y)))) p

  abstract
    projected : (x y : L) → cong (fst ∘ send x y) cell ≡ cross (loop x) (loop y)
    projected x y = mapped f l r ∙ cong₂ cross
      (cong-∙ f (merid a) (sym (merid base))) (cong-∙ f (merid b) (sym (merid base)))
      where
      f : Susp Letters → Susp L
      f = suspFun (pair x y)

  rim : join L L → typ M.F
  rim (inl x) = pt M.F
  rim (inr y) = pt M.F
  rim (push x y i) = send x y (cell i)

  white : join L L → Susp L
  white (inl x) = north
  white (inr y) = north
  white (push x y i) = ((loop y ∙ refl) ∙ (loop x ∙ refl)) i

  abstract
    projects : (z : join L L) → white z ≡ fst (rim z)
    projects (inl x) = loop x
    projects (inr y) = sym (loop y)
    projects (push x y i) j = compPathR→PathP {p = loop x} {q = sym (loop y)}
      {r = (loop y ∙ refl) ∙ (loop x ∙ refl)} {s = cong (fst ∘ send x y) cell}
      (restore (loop x) (loop y) ∙ cong (λ z → loop x ∙ z ∙ loop y) (sym (projected x y))) j i

module Natural {X : Pointed₀} {Y : Type₀} (f : typ X → Y) where
  module A = At X
  module B = At (Y , f (pt X))

  both : join (typ X) (typ X) → join Y Y
  both (inl x) = inl (f x)
  both (inr y) = inr (f y)
  both (push x y i) = push (f x) (f y) i

  image : typ A.M.F → typ B.M.F
  image (z , p) = suspFun f z , cong (cong (suspFun (suspFun f))) p

  private
    module Pair (x y : typ X) where
      on : (a : Letters) → f (A.pair x y a) ≡ B.pair (f x) (f y) a
      on base = refl
      on a = refl
      on b = refl

      once : (s : Susp Letters) → suspFun f (suspFun (A.pair x y) s) ≡
        suspFun (B.pair (f x) (f y)) s
      once north = refl
      once south = refl
      once (merid l i) j = merid (on l j) i

      twice : (s : Susp (Susp Letters)) →
        suspFun (suspFun f) (suspFun (suspFun (A.pair x y)) s) ≡
          suspFun (suspFun (B.pair (f x) (f y))) s
      twice north = refl
      twice south = refl
      twice (merid l i) j = merid (once l j) i

      edge : (s : typ T.F) → image (A.send x y s) ≡ B.send (f x) (f y) s
      edge (z , p) i = once z i , λ j k → twice (p j k) i

  abstract
    natural : (z : join (typ X) (typ X)) → image (A.rim z) ≡ B.rim (both z)
    natural (inl x) = refl
    natural (inr y) = refl
    natural (push x y i) j = Pair.edge x y (cell i) j
