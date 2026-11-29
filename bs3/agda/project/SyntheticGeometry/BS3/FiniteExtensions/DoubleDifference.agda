{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.DoubleDifference where

-- Ordinary double-loop action, including the non-definitional unit of
-- cubical path concatenation.  The simply connected two-type hypothesis
-- is the one already required by the cohomology witness construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport

action : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x : A}
  → Double x → Double (f x)
action f = cong (cong f)
pair : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} {a : A} {b : B}
  → Double a → Double b → Double (a , b)
pair u v i j = u i j , v i j

pair-product : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} {a : A} {b : B}
  (u v : Double a) (s t : Double b) → pair (u ∙ v) (s ∙ t) ≡ pair u s ∙ pair v t
pair-product u v s t = cong₂ pair
  (sym (cong-∙ (cong fst) (pair u s) (pair v t)))
  (sym (cong-∙ (cong snd) (pair u s) (pair v t)))
pair-decompose : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} {a : A} {b : B}
  (u : Double a) (v : Double b) → pair u v ≡ pair u refl ∙ pair refl v
pair-decompose u v = cong₂ pair (rUnit u) (lUnit v) ∙ pair-product u refl refl v

carry-action : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A}
  (p : x ≡ y) (u : Double x) → carry (cong f p) (action f u) ≡ action f (carry p u)
carry-action {A = A} f {x = x} p = J
  (λ y p → (u : Double x) → carry (cong f p) (action f u) ≡ action f (carry p u))
  (λ u → carry-refl (action f u) ∙ cong (action f) (sym (carry-refl u))) p
carry-pair : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} {a a' : A} {b b' : B}
  (p : a ≡ a') (q : b ≡ b') (u : Double a) (v : Double b)
  → carry (λ i → p i , q i) (pair u v) ≡ pair (carry p u) (carry q v)
carry-pair {a = a} {b = b} p q = J
  (λ a' p → (b' : _) (q : b ≡ b') (u : Double a) (v : Double b)
    → carry (λ i → p i , q i) (pair u v) ≡ pair (carry p u) (carry q v))
  (λ b' q → J
    (λ b' q → (u : Double a) (v : Double b)
      → carry (λ i → a , q i) (pair u v) ≡ pair (carry refl u) (carry q v))
    (λ u v → carry-refl (pair u v) ∙ cong₂ pair (sym (carry-refl u)) (sym (carry-refl v))) q)
  p _ q

action-homotopy : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} {f g : A → B}
  (h : (a : A) → f a ≡ g a) {x : A} (u : Double x)
  → carry (h x) (action f u) ≡ action g u
action-homotopy h {x = x} u = fromPathP {A = λ k → Double (h x k)} (λ k i j → h (u i j) k)

carry-independent : {ℓ : Level} {Y : Type ℓ} → isOfHLevel 4 Y → isConnected 3 Y
  → {x y : Y} (p q : x ≡ y) (u : Double x) → carry p u ≡ carry q u
carry-independent level connected {x} {y} p q u = Tr.rec
  (level y y refl refl (carry p u) (carry q u))
  (λ eq → cong (λ r → carry r u) eq)
  (isConnectedPath 1 (isConnectedPath 2 connected x y) p q .fst)

module Difference {ℓ : Level} {Z : Type ℓ} (z : Z)
  (level-Y : isOfHLevel 4 (z ≡ z)) (connected-Y : isConnected 3 (z ≡ z)) where
  Y = z ≡ z
  e : Y
  e = refl
  difference : Y × Y → Y
  difference (p , q) = sym p ∙ q
  unit : difference (e , e) ≡ e
  unit = sym (lUnit refl)
  based : Double (e , e) → Double e
  based u = carry unit (action difference u)
  based-product : (u v : Double (e , e)) → based (u ∙ v) ≡ based u ∙ based v
  based-product u v = cong (carry unit) (cong-∙ (cong difference) u v)
    ∙ carry-product unit (action difference u) (action difference v)
  right : (v : Double e) → based (pair refl v) ≡ v
  right v = action-homotopy (λ p → sym (lUnit p)) v
  diagonal : (u : Double e) → based (pair u u) ≡ refl
  diagonal u = carry-independent level-Y connected-Y unit (lCancel e) (action difference (pair u u))
    ∙ action-homotopy lCancel u
  separate : (u v : Double e) → based (pair u v) ≡ based (pair u refl) ∙ v
  separate u v = cong based (pair-decompose u v) ∙ based-product (pair u refl) (pair refl v)
    ∙ cong (based (pair u refl) ∙_) (right v)
  inverse : (u : Double e) → based (pair u refl) ≡ sym u
  inverse u = rUnit _ ∙ cong (based (pair u refl) ∙_) (sym (rCancel u))
    ∙ assoc (based (pair u refl)) u (sym u)
    ∙ cong (_∙ sym u) (sym (separate u u) ∙ diagonal u) ∙ sym (lUnit (sym u))
  value : (u v : Double e) → based (pair u v) ≡ sym u ∙ v
  value u v = separate u v ∙ cong (_∙ v) (inverse u)
  at : {a b : Y} (p : a ≡ e) (q : b ≡ e) (u : Double a) (v : Double b)
    → carry (cong difference (λ i → p i , q i) ∙ unit) (action difference (pair u v))
      ≡ sym (carry p u) ∙ carry q v
  at p q u v = substComposite Double (cong difference (λ i → p i , q i)) unit (action difference (pair u v))
    ∙ cong (carry unit) (carry-action difference (λ i → p i , q i) (pair u v))
    ∙ cong based (carry-pair p q u v) ∙ value (carry p u) (carry q v)
