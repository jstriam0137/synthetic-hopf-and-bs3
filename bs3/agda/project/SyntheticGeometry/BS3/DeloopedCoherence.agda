{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.DeloopedCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
import SyntheticGeometry.BS3.LoopMultiplication as LM

private
  variable
    ℓ ℓ' : Level

record Laws (X : Pointed ℓ) (m : typ X → typ X → typ X) : Type ℓ where
  field
    unit-left : (x : typ X) → m (pt X) x ≡ x
    unit-right : (x : typ X) → m x (pt X) ≡ x
    reciprocal : typ X → typ X
    inverse-left : (x : typ X) → m (reciprocal x) x ≡ pt X
    inverse-right : (x : typ X) → m x (reciprocal x) ≡ pt X
    associator : (x y z : typ X) → m x (m y z) ≡ m (m x y) z
    pentagonator : (w x y z : typ X)
      → (cong (m w) (associator x y z) ∙ associator w (m x y) z)
          ∙ cong (λ a → m a z) (associator w x y)
      ≡ associator w x (m y z) ∙ associator (m w x) y z
    triangulator : (x y : typ X)
      → associator x (pt X) y ∙ cong (λ a → m a y) (unit-right x)
      ≡ cong (m x) (unit-left y)

path-pentagon : {A : Type ℓ} {a b c d e : A}
  (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
  → (cong (p ∙_) (assoc q r s) ∙ assoc p (q ∙ r) s)
      ∙ cong (_∙ s) (assoc p q r)
  ≡ assoc p q (r ∙ s) ∙ assoc (p ∙ q) r s
path-pentagon p q r s =
  sym (doubleCompPath-elim (cong (p ∙_) (assoc q r s))
    (assoc p (q ∙ r) s) (cong (_∙ s) (assoc p q r)))
  ∙ sym (pentagonIdentity p q r s)

Triangle : {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) → Type ℓ
Triangle p q = assoc p refl q ∙ cong (_∙ q) (sym (rUnit p))
  ≡ cong (p ∙_) (sym (compPath-filler' refl q))

path-triangle : {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c)
  → Triangle p q
path-triangle p q = cong fst
  (compPath-unique refl (assoc p refl q) (cong (_∙ q) (sym (rUnit p)))
    ((assoc p refl q ∙ cong (_∙ q) (sym (rUnit p))) ,
      compPath-filler (assoc p refl q) (cong (_∙ q) (sym (rUnit p))))
    (cong (p ∙_) (sym (compPath-filler' refl q)) ,
      (λ j i → compPath-filler p refl (~ j ∧ i)
        ∙ compPath-filler' refl q (~ i))))

loop-laws : (B : Pointed ℓ) → Laws ((pt B ≡ pt B) , refl) _∙_
loop-laws B .Laws.unit-left p = sym (compPath-filler' refl p)
loop-laws B .Laws.unit-right p = sym (rUnit p)
loop-laws B .Laws.reciprocal = sym
loop-laws B .Laws.inverse-left = lCancel
loop-laws B .Laws.inverse-right = rCancel
loop-laws B .Laws.associator = assoc
loop-laws B .Laws.pentagonator = path-pentagon
loop-laws B .Laws.triangulator = path-triangle

-- Same-universe pointed equivalence induction produces all laws together
-- on the exact inverse/concatenation/forward multiplication.
pull-laws-same : (B : Pointed ℓ) {X : Pointed ℓ}
  (e : X ≃∙ ((pt B ≡ pt B) , refl)) → Laws X (LM.multiply B X e)
pull-laws-same B = Equiv∙J
  (λ X e → Laws X (LM.multiply B X e)) (loop-laws B)

conjugate : {X : Pointed ℓ} {Y : Pointed ℓ'}
  → (typ Y → typ Y → typ Y) → X ≃∙ Y → typ X → typ X → typ X
conjugate m e x y = invEq (fst e) (m (fst (fst e) x) (fst (fst e) y))

pull-algebra-laws-same : (Y : Pointed ℓ) (m : typ Y → typ Y → typ Y)
  → Laws Y m → {X : Pointed ℓ} (e : X ≃∙ Y) → Laws X (conjugate m e)
pull-algebra-laws-same Y m h = Equiv∙J (λ X e → Laws X (conjugate m e)) h

lift-multiply : {A : Type ℓ} (ℓ' : Level)
  → (A → A → A) → Lift ℓ' A → Lift ℓ' A → Lift ℓ' A
lift-multiply ℓ' m x y = lift (m (lower x) (lower y))

map-pentagon : {A : Type ℓ} {B : Type ℓ'} {a b c d e : A}
  (f : A → B) (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
  (s : a ≡ e) (t : e ≡ d)
  → (p ∙ q) ∙ r ≡ s ∙ t
  → (cong f p ∙ cong f q) ∙ cong f r ≡ cong f s ∙ cong f t
map-pentagon f p q r s t h =
  cong (_∙ cong f r) (sym (cong-∙ f p q))
  ∙ sym (cong-∙ f (p ∙ q) r)
  ∙ cong (cong f) h
  ∙ cong-∙ f s t

map-triangle : {A : Type ℓ} {B : Type ℓ'} {a b c : A}
  (f : A → B) (p : a ≡ b) (q : b ≡ c) (r : a ≡ c)
  → p ∙ q ≡ r → cong f p ∙ cong f q ≡ cong f r
map-triangle f p q r h = sym (cong-∙ f p q) ∙ cong (cong f) h

lift-laws : {X : Pointed ℓ} (ℓ' : Level) (m : typ X → typ X → typ X)
  → Laws X m → Laws (Lift∙ ℓ' X) (lift-multiply ℓ' m)
lift-laws ℓ' m h .Laws.unit-left x i = lift (Laws.unit-left h (lower x) i)
lift-laws ℓ' m h .Laws.unit-right x i = lift (Laws.unit-right h (lower x) i)
lift-laws ℓ' m h .Laws.reciprocal x = lift (Laws.reciprocal h (lower x))
lift-laws ℓ' m h .Laws.inverse-left x i = lift (Laws.inverse-left h (lower x) i)
lift-laws ℓ' m h .Laws.inverse-right x i = lift (Laws.inverse-right h (lower x) i)
lift-laws ℓ' m h .Laws.associator x y z i =
  lift (Laws.associator h (lower x) (lower y) (lower z) i)
lift-laws ℓ' m h .Laws.pentagonator w x y z =
  map-pentagon lift _ _ _ _ _
    (Laws.pentagonator h (lower w) (lower x) (lower y) (lower z))
lift-laws ℓ' m h .Laws.triangulator x y =
  map-triangle lift _ _ _ (Laws.triangulator h (lower x) (lower y))

lower-laws : {X : Pointed ℓ} (ℓ' : Level) (m : typ X → typ X → typ X)
  → Laws (Lift∙ ℓ' X) (lift-multiply ℓ' m) → Laws X m
lower-laws ℓ' m h .Laws.unit-left x i = lower (Laws.unit-left h (lift x) i)
lower-laws ℓ' m h .Laws.unit-right x i = lower (Laws.unit-right h (lift x) i)
lower-laws ℓ' m h .Laws.reciprocal x = lower (Laws.reciprocal h (lift x))
lower-laws ℓ' m h .Laws.inverse-left x i = lower (Laws.inverse-left h (lift x) i)
lower-laws ℓ' m h .Laws.inverse-right x i = lower (Laws.inverse-right h (lift x) i)
lower-laws ℓ' m h .Laws.associator x y z i =
  lower (Laws.associator h (lift x) (lift y) (lift z) i)
lower-laws ℓ' m h .Laws.pentagonator w x y z =
  map-pentagon lower _ _ _ _ _
    (Laws.pentagonator h (lift w) (lift x) (lift y) (lift z))
lower-laws ℓ' m h .Laws.triangulator x y =
  map-triangle lower _ _ _ (Laws.triangulator h (lift x) (lift y))

-- Lift both types only to their common universe, then lower the entire
-- law package. This is ordinary universe-polymorphic lifting, not resizing.
pull-laws : (B : Pointed ℓ) {X : Pointed ℓ'}
  (e : X ≃∙ ((pt B ≡ pt B) , refl)) → Laws X (LM.multiply B X e)
pull-laws {ℓ = ℓ} {ℓ' = ℓ'} B {X = X} e =
  lower-laws ℓ (LM.multiply B X e)
    (pull-algebra-laws-same (Lift∙ ℓ' ((pt B ≡ pt B) , refl))
      (lift-multiply ℓ' _∙_) (lift-laws ℓ' _∙_ (loop-laws B))
      (Lift∙≃Lift∙ e))
