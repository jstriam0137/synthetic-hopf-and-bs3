{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.RimTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.RegionalChart as R

module Square {ℓX ℓZ ℓB ℓY : Level}
  {X : Type ℓX} {Z : Type ℓZ} {B : Type ℓB} {Y : Type ℓY}
  (f : X → Y) (k : Z → Y) (split : X → Z)
  (back : (x : X) → k (split x) ≡ f x)
  (reg : B → Z) {center : Y} (rho : (t : B) → k (reg t) ≡ center) where

  move : (x : X) {v : Z} → split x ≡ v → f x ≡ k v
  move x w = sym (back x) ∙ cong k w

  private
    append : (x : X) {u v : Z} (p : split x ≡ u) (q : u ≡ v)
      → move x (p ∙ q) ≡ move x p ∙ cong k q
    append x p q = cong (sym (back x) ∙_) (cong-∙ k p q)
      ∙ assoc (sym (back x)) (cong k p) (cong k q)

    prefix : {x y : X} (p : x ≡ y) {z : Z} (q : split y ≡ z)
      → move x (cong split p ∙ q) ≡ cong f p ∙ move y q
    prefix {x} {y} p q = cong (sym (back x) ∙_) (cong-∙ k (cong split p) q)
      ∙ assoc (sym (back x)) (cong (k ∘ split) p) (cong k q)
      ∙ cong (_∙ cong k q) (sym (Square→compPath (λ i j → sym (back (p i)) j)))
      ∙ sym (assoc (cong f p) (sym (back y)) (cong k q))

    radius-natural : {t₀ t : B} (p : t₀ ≡ t)
      → cong (k ∘ reg) p ∙ rho t ≡ rho t₀
    radius-natural p = Square→compPath (λ i j → rho (p i) j) ∙ sym (rUnit _)

    cancel : {a b c d : Y} (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
      → p ∙ q ≡ r ∙ s → q ≡ (sym p ∙ r) ∙ s
    cancel p q r s equation = lUnit q
      ∙ cong (_∙ q) (sym (lCancel p))
      ∙ sym (assoc (sym p) p q)
      ∙ cong (sym p ∙_) equation ∙ assoc (sym p) r s

  transfer : {x₀ x : X} (same : x₀ ≡ x) {t₀ t : B} (inside : t₀ ≡ t)
    {u : Z} (c : split x₀ ≡ reg t₀) (w : split x ≡ u) (seam : u ≡ reg t)
    (square : (cong split (sym same) ∙ c) ∙ cong reg inside ≡ w ∙ seam)
    (r₀ : f x₀ ≡ center) (radial : move x₀ c ∙ rho t₀ ≡ r₀)
    {z : Y} (h : f x ≡ z) (l : z ≡ center)
    (meridian : cong f (sym same) ∙ r₀ ≡ h ∙ l)
    → cong k seam ∙ rho t ≡ (sym (move x w) ∙ h) ∙ l
  transfer {x₀} {x} same {t₀} {t} inside c w seam square r₀ radial h l meridian =
    cancel (move x w) (cong k seam ∙ rho t) h l
      (assoc (move x w) (cong k seam) (rho t)
      ∙ cong (_∙ rho t) (sym (append x w seam))
      ∙ cong (λ p → move x p ∙ rho t) (sym square)
      ∙ cong (_∙ rho t) (append x (cong split (sym same) ∙ c) (cong reg inside))
      ∙ sym (assoc (move x (cong split (sym same) ∙ c)) (cong (k ∘ reg) inside) (rho t))
      ∙ cong (move x (cong split (sym same) ∙ c) ∙_) (radius-natural inside)
      ∙ cong (_∙ rho t₀) (prefix (sym same) c)
      ∙ sym (assoc (cong f (sym same)) (move x₀ c) (rho t₀))
      ∙ cong (cong f (sym same) ∙_) radial ∙ meridian)

module Region {ℓ ℓY : Level} {S Q X : Type ℓ} {Y : Type ℓY}
  (B : S → Type ℓ) (i : (s : S) → Q → B s) (F : S → Type ℓ)
  (split : X ≃ G.Families.Glued B i) (local : (s : S) → F s ≃ B s)
  (include : (s : S) → F s → X)
  (region : (s : S) (z : F s) → split .fst (include s z)
    ≡ G.Families.region B i s (local s .fst z))
  (post : Jn.join S Q → Y) (f : X → Y)
  (radial : (s : S) (z : F s) → f (include s z) ≡ post (Jn.inl s)) where
  module Base = R.Sorted B i F split local include region post f radial
    using (radius; radius-beta)
  module Parts = G.Families B i using (equator; from-region; region)
  observed : G.Families.Glued B i → Y
  observed = f ∘ invEq split
  back : (x : X) → observed (split .fst x) ≡ f x
  back x = cong f (retEq split x)

  module Boundary (rim : Q → X) (local-rim : (s : S) → Q → F s)
    (outside : (q : Q) → split .fst (rim q) ≡ Parts.equator q)
    (inside : (s : S) (q : Q) → local s .fst (local-rim s q) ≡ i s q)
    (included : (s : S) (q : Q) → include s (local-rim s q) ≡ rim q)
    (square : (s : S) (q : Q)
      → (cong (split .fst) (sym (included s q)) ∙ region s (local-rim s q))
          ∙ cong (Parts.region s) (inside s q)
        ≡ outside q ∙ Parts.from-region s q)
    (h : (q : Q) → f (rim q) ≡ post (Jn.inr q))
    (m : (s : S) (q : Q) → cong f (sym (included s q)) ∙ radial s (local-rim s q)
      ≡ h q ∙ cong post (sym (Jn.push s q))) where

    angular : (q : Q) → observed (Parts.equator q) ≡ post (Jn.inr q)
    angular q = sym (sym (back (rim q)) ∙ cong observed (outside q)) ∙ h q

    meridian : (s : S) (q : Q)
      → cong observed (Parts.from-region s q) ∙ Base.radius s (i s q)
        ≡ angular q ∙ cong post (sym (Jn.push s q))
    meridian s q = Square.transfer f observed (split .fst) back (Parts.region s) (Base.radius s)
      (included s q) (inside s q) (region s (local-rim s q)) (outside q) (Parts.from-region s q)
      (square s q) (radial s (local-rim s q))
      (cong ((sym (back (include s (local-rim s q))) ∙ cong observed (region s (local-rim s q))) ∙_)
        (Base.radius-beta s (local-rim s q))
        ∙ assoc _ _ _ ∙ cong (_∙ radial s (local-rim s q)) (rCancel _) ∙ sym (lUnit _))
      (h q) (cong post (sym (Jn.push s q))) (m s q)
