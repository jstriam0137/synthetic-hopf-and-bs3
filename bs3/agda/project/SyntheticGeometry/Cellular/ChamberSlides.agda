{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ChamberSlides where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; _or_; _and_; if_then_else_)
open import Cubical.Data.Bool.Properties using (false≢true; true≢false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.HITs.S1 as C
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.ChamberCollection as CC

private
  variable
    ℓF ℓE ℓX ℓT : Level

data Slot : Type₀ where
  first last long : Slot

slot-equal : Slot → Slot → Bool
slot-equal first first = true
slot-equal last last = true
slot-equal long long = true
slot-equal _ _ = false

slot-sound : (a b : Slot) → slot-equal a b ≡ true → a ≡ b
slot-sound first first _ = refl
slot-sound last last _ = refl
slot-sound long long _ = refl
slot-sound first last p = Empty.rec (false≢true p)
slot-sound first long p = Empty.rec (false≢true p)
slot-sound last first p = Empty.rec (false≢true p)
slot-sound last long p = Empty.rec (false≢true p)
slot-sound long first p = Empty.rec (false≢true p)
slot-sound long last p = Empty.rec (false≢true p)
slot-self : (a : Slot) → slot-equal a a ≡ true
slot-self first = refl
slot-self last = refl
slot-self long = refl
slot-complete : (a b : Slot) → a ≡ b → slot-equal a b ≡ true
slot-complete a b p = cong (slot-equal a) (sym p) ∙ slot-self a

test-sound : {F : Type ℓF} (dec : Discrete F) (u v : F)
  → CC.test dec u v ≡ true → u ≡ v
test-sound dec u v h with dec u v
... | yes p = p
... | no n = Empty.rec (false≢true h)
test-complete : {F : Type ℓF} (dec : Discrete F) (u v : F)
  → u ≡ v → CC.test dec u v ≡ true
test-complete dec u v p = cong (CC.test dec u) (sym p) ∙ CC.test-self dec u

boolean-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
boolean-ext true true _ _ = refl
boolean-ext false false _ _ = refl
boolean-ext true false f _ = sym (f refl)
boolean-ext false true _ g = g refl
or-sound : (a b : Bool) → a or b ≡ true → (a ≡ true) ⊎ (b ≡ true)
or-sound true _ _ = inl refl
or-sound false b p = inr p
or-complete : (a b : Bool) → (a ≡ true) ⊎ (b ≡ true) → a or b ≡ true
or-complete true _ _ = refl
or-complete false _ (inl p) = Empty.rec (false≢true p)
or-complete false _ (inr p) = p
and-sound : (a b : Bool) → a and b ≡ true → (a ≡ true) × (b ≡ true)
and-sound true b p = refl , p
and-sound false b p = Empty.rec (false≢true p)
and-complete : (a b : Bool) → (a ≡ true) × (b ≡ true) → a and b ≡ true
and-complete true b (_ , p) = p
and-complete false b (p , _) = Empty.rec (false≢true p)

module Shape {F : Type ℓF} {E : Type ℓE} (side : F → Slot → E) (positive : F → Bool) where
  record Pair (u v : F) : Type (ℓ-max ℓF ℓE) where
    field
      shared : E
      position : Slot
      opposite : positive u ≡ not (positive v)
      left-hit : side u position ≡ shared
      right-hit : side v position ≡ shared
      all-hits : (f : F) (k : Slot) → side f k ≡ shared
        → ((u ≡ f) ⊎ (v ≡ f)) × (k ≡ position)
  open Pair public

  data Walk (root : F) : F → Type (ℓ-max ℓF ℓE) where
    stay : Walk root root
    next : {a b : F} → Pair a b → Walk root b → Walk root a

  swap : {u v : F} → Pair u v → Pair v u
  shared (swap p) = shared p
  position (swap p) = position p
  opposite (swap {v = v} p) = sym (double-negation (positive v)) ∙ cong not (sym (opposite p))
    where
    double-negation : (b : Bool) → not (not b) ≡ b
    double-negation true = refl
    double-negation false = refl
  left-hit (swap p) = right-hit p
  right-hit (swap p) = left-hit p
  all-hits (swap p) f k h with all-hits p f k h
  ... | inl a , q = inr a , q
  ... | inr a , q = inl a , q

  chain : {u v w : F} → Walk v u → Walk w v → Walk w u
  chain stay b = b
  chain (next p a) b = next p (chain a b)
  reverse : {u v : F} → Walk v u → Walk u v
  reverse stay = stay
  reverse (next p a) = chain (reverse a) (next (swap p) stay)

  distinct : (u v : F) → Pair u v → ¬ (u ≡ v)
  distinct u v p q = no-self-neg (positive v) (sym (cong positive q) ∙ opposite p)
    where
    no-self-neg : (b : Bool) → ¬ (b ≡ not b)
    no-self-neg true = true≢false
    no-self-neg false = false≢true

  module Calculus (decF : Discrete F) (decE : Discrete E) (X : Pointed ℓX) where
    module Collection = CC.Collection decF positive X
    open Collection public hiding (module Realize)
    Edges = E → Weight
    hit : F → F → F → Bool
    hit u v f = CC.test decF u f or CC.test decF v f
    differential : Edges → Faces
    differential m f q = (m (side f first) q ∙ m (side f last) q) ∙ sym (m (side f long) q)

    test-side : (u v : F) (p : Pair u v) (f : F) (k : Slot)
      → CC.test decE (side f k) (shared p) ≡ hit u v f and slot-equal k (position p)
    test-side u v p f k = boolean-ext _ _ forward backward
      where
      forward : CC.test decE (side f k) (shared p) ≡ true
        → hit u v f and slot-equal k (position p) ≡ true
      forward h = and-complete _ _ (which (fst data') , slot-complete k (position p) (snd data'))
        where
        data' = all-hits p f k (test-sound decE _ _ h)
        which : (u ≡ f) ⊎ (v ≡ f) → hit u v f ≡ true
        which (inl a) = or-complete _ _ (inl (test-complete decF u f a))
        which (inr b) = or-complete _ _ (inr (test-complete decF v f b))
      backward : hit u v f and slot-equal k (position p) ≡ true
        → CC.test decE (side f k) (shared p) ≡ true
      backward h = test-complete decE _ _ (cong (side f) k-equal ∙ which faces)
        where
        data' = and-sound _ _ h
        k-equal = slot-sound k (position p) (snd data')
        faces = or-sound (CC.test decF u f) (CC.test decF v f) (fst data')
        which : (CC.test decF u f ≡ true) ⊎ (CC.test decF v f ≡ true)
          → side f (position p) ≡ shared p
        which (inl a) = cong (λ x → side x (position p)) (sym (test-sound decF u f a)) ∙ left-hit p
        which (inr b) = cong (λ x → side x (position p)) (sym (test-sound decF v f b)) ∙ right-hit p

    edge-value : Slot → DoubleLoops → DoubleLoops
    edge-value first z = z
    edge-value last z = z
    edge-value long z = sym z
    mark-edge : (u v : F) → Pair u v → Weight → Edges
    mark-edge u v p w e q = if CC.test decE e (shared p)
      then edge-value (position p) (orient (positive u) (w q)) else refl

    boundary-mark : (u v : F) (p : Pair u v) (w : Weight) (f : F) (q : C.S¹)
      → differential (mark-edge u v p w) f q
        ≡ (if hit u v f then orient (positive u) (w q) else refl)
    boundary-mark u v p w f q =
      (λ i → ((if test-side u v p f first i then z else refl)
        ∙ (if test-side u v p f last i then z else refl))
        ∙ sym (if test-side u v p f long i then z else refl))
      ∙ algebra (position p) (hit u v f) (orient (positive u) (w q))
      where
      z = edge-value (position p) (orient (positive u) (w q))
      algebra : (j : Slot) (b : Bool) (x : DoubleLoops)
        → ((if b and slot-equal first j then edge-value j x else refl)
          ∙ (if b and slot-equal last j then edge-value j x else refl))
          ∙ sym (if b and slot-equal long j then edge-value j x else refl)
          ≡ (if b then x else refl)
      algebra first true x = cong (_∙ refl) (sym (rUnit x)) ∙ sym (rUnit x)
      algebra last true x = cong (_∙ refl) (sym (lUnit x)) ∙ sym (rUnit x)
      algebra long true x = cong (_∙ x) (sym (rUnit refl)) ∙ sym (lUnit x)
      algebra first false x = cong (_∙ refl) (sym (rUnit refl)) ∙ sym (rUnit refl)
      algebra last false x = cong (_∙ refl) (sym (rUnit refl)) ∙ sym (rUnit refl)
      algebra long false x = cong (_∙ refl) (sym (rUnit refl)) ∙ sym (rUnit refl)

    slide : (u v : F) (p : Pair u v) (w : Weight) (n : Faces)
      → put u w n ≡ (λ f q → differential (mark-edge u v p w) f q ∙ put v w n f q)
    slide u v p w n = funExt λ f → funExt λ q →
      at f (CC.test decF u f) (CC.test decF v f)
        (λ h → test-sound decF u f h) (λ h → test-sound decF v f h) q
      ∙ cong (_∙ put v w n f q) (sym (boundary-mark u v p w f q))
      where
      at : (f : F) (a b : Bool) → (a ≡ true → u ≡ f) → (b ≡ true → v ≡ f)
        → (q : C.S¹)
        → (if a then oriented u w q ∙ n f q else n f q)
          ≡ (if a or b then oriented u w q else refl)
            ∙ (if b then oriented v w q ∙ n f q else n f q)
      at f true true a b q = Empty.rec (distinct u v p (a refl ∙ sym (b refl)))
      at f true false a b q = refl
      at f false true a b q = sym
        (cong (λ c → orient c (w q) ∙ (oriented v w q ∙ n f q)) (opposite p)
          ∙ cancel-orient (positive v) (w q) (n f q))
      at f false false a b q = lUnit (n f q)

    module Realize (T : Type ℓT) (realize : Faces → T)
      (boundary : (m : Edges) (n : Faces)
        → PT.∥ (realize (λ f q → differential m f q ∙ n f q) ≡ realize n) ∥₁) where
      along-pair : (u v : F) (p : Pair u v) (w : Weight) (n : Faces)
        → PT.∥ (realize (put u w n) ≡ realize (put v w n)) ∥₁
      along-pair u v p w n = PT.map (λ r → cong realize (slide u v p w n) ∙ r)
        (boundary (mark-edge u v p w) (put v w n))
      along-walk : (u v : F) → Walk v u → (w : Weight) (n : Faces)
        → PT.∥ (realize (put u w n) ≡ realize (put v w n)) ∥₁
      along-walk u .u stay w n = PT.∣ refl ∣₁
      along-walk u v (next {b = b} p path) w n = PT.rec PT.squash₁
        (λ a → PT.map (a ∙_) (along-walk b v path w n)) (along-pair u b p w n)
