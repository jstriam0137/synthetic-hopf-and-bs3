{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CirclePasting where

-- Calibrate a full circle homotopy at its marked point in a proved
-- groupoid, and paste its image with complete radial paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
import Cubical.HITs.S1 as Circle

private
  variable ℓ ℓ' : Level

elim-prop : {P : Circle.S¹ → Type ℓ} → ((z : Circle.S¹) → isProp (P z))
  → P Circle.base → (z : Circle.S¹) → P z
elim-prop prop at-base Circle.base = at-base
elim-prop prop at-base (Circle.loop i) =
  isProp→PathP (λ i → prop (Circle.loop i)) at-base at-base i

route : {X : Type ℓ} {a b c d : X} → a ≡ b → a ≡ c → c ≡ d → b ≡ d
route l q r = sym l ∙ q ∙ r

cancel : {X : Type ℓ} {a b c : X} (p : a ≡ b) (q : b ≡ c)
  → sym p ∙ (p ∙ q) ≡ q
cancel p q = assoc (sym p) p q ∙ cong (_∙ q) (lCancel p) ∙ sym (lUnit q)

pastes : {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) {a b c d : X}
  (l : a ≡ b) (q : a ≡ c) (r : c ≡ d) {u v : Y}
  (left : f b ≡ u) (inleft : f a ≡ u)
  (right : f d ≡ v) (inright : f c ≡ v) (p : v ≡ u)
  → cong f l ∙ left ≡ inleft → cong f r ∙ right ≡ inright
  → cong f q ∙ (inright ∙ p) ≡ inleft
  → cong f (route l q r) ∙ (right ∙ p) ≡ left
pastes f l q r left inleft right inright p hit-l hit-r hit =
  cong (_∙ (right ∙ p))
    (cong-∙ f (sym l) (q ∙ r) ∙ cong (sym (cong f l) ∙_) (cong-∙ f q r))
  ∙ sym (assoc (sym (cong f l)) (cong f q ∙ cong f r) (right ∙ p))
  ∙ cong (sym (cong f l) ∙_)
    (sym (assoc (cong f q) (cong f r) (right ∙ p))
      ∙ cong (cong f q ∙_)
        (assoc (cong f r) right p ∙ cong (_∙ p) hit-r)
      ∙ hit ∙ sym hit-l)
  ∙ cancel (cong f l) left

calibrate : {X : Type ℓ} (one : isGroupoid X)
  {f g : Circle.S¹ → X} (p q : (z : Circle.S¹) → f z ≡ g z)
  → p Circle.base ≡ q Circle.base → (z : Circle.S¹) → p z ≡ q z
calibrate one p q at-base = elim-prop (λ z → one _ _ _ _) at-base

module Face {K C X : Type ℓ} {Y : Type ℓ'}
  (index : K → C) (f : X → Y) (boundary : C → Circle.S¹ → X)
  (dest : C → Y) (sector : (t : C) (z : Circle.S¹) → f (boundary t z) ≡ dest t)
  (number : K → C) (labels : (k : K) → index k ≡ number k)
  (center : K → Y) (on-center : (k : K) → dest (number k) ≡ center k)
  (src dst mid : K → Circle.S¹ → X)
  (left : (k : K) (z : Circle.S¹) → src k z ≡ boundary (index k) z)
  (right : (k : K) (z : Circle.S¹) → src k z ≡ mid k z)
  (step : (k : K) (z : Circle.S¹) → mid k z ≡ dst k z)
  (raw : (k : K) (z : Circle.S¹) → f (dst k z) ≡ center k) where

  faces : (k : K) → dest (index k) ≡ center k
  faces k = cong dest (labels k) ∙ on-center k
  slide : (k : K) (z : Circle.S¹)
    → sector (index k) z ∙ cong dest (labels k)
      ≡ cong f (cong (λ t → boundary t z) (labels k)) ∙ sector (number k) z
  slide k z = sym (Square→compPath (λ i j → sector (labels k i) z j))
  get-path : (k : K) (z : Circle.S¹) → dst k z ≡ boundary (number k) z
  get-path k z = sym (right k z ∙ step k z)
    ∙ (left k z ∙ cong (λ t → boundary t z) (labels k))

  private
    eliminate : {a b c : X} (p : a ≡ b) (q : a ≡ c)
      → p ∙ (sym p ∙ q) ≡ q
    eliminate p q = assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  reduce : (k : K) (z : Circle.S¹)
    → cong f (get-path k z) ∙ (sector (number k) z ∙ on-center k) ≡ raw k z
    → (cong f (left k z) ∙ sector (index k) z) ∙ faces k
      ≡ cong f (right k z) ∙ (cong f (step k z) ∙ raw k z)
  reduce k z hit =
    sym (assoc (cong f (left k z)) (sector (index k) z) (faces k))
    ∙ cong (cong f (left k z) ∙_)
      (assoc (sector (index k) z) (cong dest (labels k)) (on-center k)
        ∙ cong (_∙ on-center k) (slide k z)
        ∙ sym (assoc (cong f boundary-label) (sector (number k) z) (on-center k)))
    ∙ assoc (cong f (left k z)) (cong f boundary-label) radius
    ∙ cong (_∙ radius) (sym (cong-∙ f (left k z) boundary-label))
    ∙ cong (_∙ radius)
      (sym (cong (cong f) (eliminate (right k z ∙ step k z) (left k z ∙ boundary-label)))
        ∙ cong-∙ f (right k z ∙ step k z) (get-path k z)
        ∙ cong (_∙ cong f (get-path k z)) (cong-∙ f (right k z) (step k z)))
    ∙ sym (assoc (cong f (right k z) ∙ cong f (step k z)) (cong f (get-path k z)) radius)
    ∙ cong ((cong f (right k z) ∙ cong f (step k z)) ∙_) hit
    ∙ sym (assoc (cong f (right k z)) (cong f (step k z)) (raw k z))
    where
    boundary-label : boundary (index k) z ≡ boundary (number k) z
    boundary-label = cong (λ t → boundary t z) (labels k)
    radius : f (boundary (number k) z) ≡ center k
    radius = sector (number k) z ∙ on-center k

  from-corner : isGroupoid X → (k : K)
    (p : (z : Circle.S¹) → dst k z ≡ boundary (number k) z)
    → p Circle.base ≡ get-path k Circle.base
    → ((z : Circle.S¹) → cong f (p z) ∙ (sector (number k) z ∙ on-center k) ≡ raw k z)
    → (z : Circle.S¹)
    → (cong f (left k z) ∙ sector (index k) z) ∙ faces k
      ≡ cong f (right k z) ∙ (cong f (step k z) ∙ raw k z)
  from-corner one k p start hit z = reduce k z
    (cong (λ q → cong f q ∙ (sector (number k) z ∙ on-center k))
      (sym (calibrate one p (get-path k) start z)) ∙ hit z)
