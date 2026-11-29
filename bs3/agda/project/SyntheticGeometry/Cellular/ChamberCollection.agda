{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ChamberCollection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (module ⊎Path)
import Cubical.Data.Empty as Empty
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
open import Cubical.Homotopy.Loopspace using (Ω; EH)
import Cubical.HITs.S1 as C
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    ℓF ℓX ℓT : Level

test : {F : Type ℓF} → Discrete F → F → F → Bool
test dec u v with dec u v
... | yes _ = true
... | no _ = false

test-self : {F : Type ℓF} (dec : Discrete F) (u : F) → test dec u u ≡ true
test-self dec u with dec u u
... | yes _ = refl
... | no n = Empty.rec (n refl)

test-other : {F : Type ℓF} (dec : Discrete F) (u v : F) → ¬ (u ≡ v)
  → test dec u v ≡ false
test-other dec u v away with dec u v
... | yes p = Empty.rec (away p)
... | no _ = refl

module Weights (X : Pointed ℓX) where
  DoubleLoops = typ (Ω (Ω X))
  Weight = C.S¹ → DoubleLoops
  zero-weight : Weight
  zero-weight _ = refl
  plus : Weight → Weight → Weight
  plus a b q = a q ∙ b q
  orient : Bool → DoubleLoops → DoubleLoops
  orient true x = x
  orient false x = sym x
  orient-involution : (b : Bool) (x : DoubleLoops) → orient b (orient b x) ≡ x
  orient-involution true _ = refl
  orient-involution false _ = refl
  orient-plus : (b : Bool) (x y : DoubleLoops)
    → orient b (x ∙ y) ≡ orient b x ∙ orient b y
  orient-plus true _ _ = refl
  orient-plus false x y = symDistr x y ∙ EH {A = X} 0 (sym y) (sym x)
  orient-zero : (b : Bool) → orient b refl ≡ refl
  orient-zero true = refl
  orient-zero false = refl
  exchange : (x y z : DoubleLoops) → x ∙ (y ∙ z) ≡ y ∙ (x ∙ z)
  exchange x y z = assoc x y z ∙ cong (_∙ z) (EH {A = X} 0 x y) ∙ sym (assoc y x z)
  cancel-orient : (b : Bool) (z t : DoubleLoops)
    → orient (not b) z ∙ (orient b z ∙ t) ≡ t
  cancel-orient true z t = assoc (sym z) z t ∙ cong (_∙ t) (lCancel z) ∙ sym (lUnit t)
  cancel-orient false z t = assoc z (sym z) t ∙ cong (_∙ t) (rCancel z) ∙ sym (lUnit t)

module Collection {F : Type ℓF} (dec : Discrete F) (positive : F → Bool) (X : Pointed ℓX) where
  open Weights X public
  Faces = F → Weight
  oriented : F → Weight → Weight
  oriented f w q = orient (positive f) (w q)
  zero-faces : Faces
  zero-faces _ = zero-weight
  put : F → Weight → Faces → Faces
  put u w n f q = if test dec u f then oriented u w q ∙ n f q else n f q

  put-at : (u : F) (w : Weight) (n : Faces)
    → put u w n u ≡ (λ q → oriented u w q ∙ n u q)
  put-at u w n = cong (λ b q → if b then oriented u w q ∙ n u q else n u q) (test-self dec u)
  put-away : (u v : F) (w : Weight) (n : Faces) → ¬ (u ≡ v) → put u w n v ≡ n v
  put-away u v w n away = cong (λ b q → if b then oriented u w q ∙ n v q else n v q)
    (test-other dec u v away)

  put-sum : (f : F) (a b : Weight) (n : Faces)
    → put f a (put f b n) ≡ put f (plus a b) n
  put-sum f a b n = funExt λ d → funExt λ q → at (test dec f d) q (n d q)
    where
    at : (hit : Bool) (q : C.S¹) (z : DoubleLoops)
      → (if hit then oriented f a q ∙ (if hit then oriented f b q ∙ z else z) else
          (if hit then oriented f b q ∙ z else z))
        ≡ (if hit then oriented f (plus a b) q ∙ z else z)
    at true q z = assoc (oriented f a q) (oriented f b q) z
      ∙ cong (_∙ z) (sym (orient-plus (positive f) (a q) (b q)))
    at false q z = refl

  put-commute : (f g : F) (a b : Weight) (n : Faces)
    → put f a (put g b n) ≡ put g b (put f a n)
  put-commute f g a b n = funExt λ d → funExt λ q → at (test dec f d) (test dec g d)
    (oriented f a q) (oriented g b q) (n d q)
    where
    at : (u v : Bool) (x y z : DoubleLoops)
      → (if u then x ∙ (if v then y ∙ z else z) else (if v then y ∙ z else z))
        ≡ (if v then y ∙ (if u then x ∙ z else z) else (if u then x ∙ z else z))
    at true true x y z = exchange x y z
    at true false _ _ _ = refl
    at false true _ _ _ = refl
    at false false _ _ _ = refl

  put-null : (f : F) (n : Faces) → put f zero-weight n ≡ n
  put-null f n = funExt λ d → funExt λ q → at (test dec f d) (n d q)
    where
    at : (b : Bool) (z : DoubleLoops) → (if b then orient (positive f) refl ∙ z else z) ≡ z
    at true z = cong (_∙ z) (orient-zero (positive f)) ∙ sym (lUnit z)
    at false z = refl

  -- SumFin's first/remaining convention is used consistently below.
  stack : (k : ℕ) → (Fin k → F) → (Fin k → Weight) → Faces → Faces
  stack zero ys ws h = h
  stack (suc k) ys ws h = stack k (λ i → ys (fsuc i)) (λ i → ws (fsuc i))
    (put (ys fzero) (ws fzero) h)
  sum-weights : (k : ℕ) → (Fin k → Weight) → Weight
  sum-weights zero ws = zero-weight
  sum-weights (suc k) ws = plus (ws fzero) (sum-weights k (λ i → ws (fsuc i)))

  outside : (k : ℕ) (ys : Fin k → F) (ws : Fin k → Weight) (h : Faces) (v : F)
    → ((i : Fin k) → ¬ (ys i ≡ v)) → stack k ys ws h v ≡ h v
  outside zero _ _ _ _ _ = refl
  outside (suc k) ys ws h v away =
    outside k (λ i → ys (fsuc i)) (λ i → ws (fsuc i)) (put (ys fzero) (ws fzero) h) v
      (λ i → away (fsuc i))
    ∙ put-away (ys fzero) v (ws fzero) h (away fzero)

  inside : (k : ℕ) (ys : Fin k → F) (ws : Fin k → Weight) (h : Faces)
    → ((a b : Fin k) → ys a ≡ ys b → a ≡ b) → (i : Fin k) (q : C.S¹)
    → stack k ys ws h (ys i) q ≡ oriented (ys i) (ws i) q ∙ h (ys i) q
  inside zero _ _ _ _ ()
  inside (suc k) ys ws h inj fzero q =
    funExt⁻ (outside k (λ i → ys (fsuc i)) (λ i → ws (fsuc i))
      (put (ys fzero) (ws fzero) h) (ys fzero)
      (λ i p → ⊎Path.inl≢inr tt i (sym (inj (fsuc i) fzero p)))) q
    ∙ funExt⁻ (put-at (ys fzero) (ws fzero) h) q
  inside (suc k) ys ws h inj (fsuc i) q =
    inside k (λ i → ys (fsuc i)) (λ i → ws (fsuc i))
      (put (ys fzero) (ws fzero) h)
      (λ a b p → lower (⊎Path.encode (fsuc a) (fsuc b) (inj (fsuc a) (fsuc b) p))) i q
    ∙ cong (oriented (ys (fsuc i)) (ws (fsuc i)) q ∙_)
      (funExt⁻ (put-away (ys fzero) (ys (fsuc i)) (ws fzero) h
        (λ p → ⊎Path.inl≢inr tt i (inj fzero (fsuc i) p))) q)

  module Realize (T : Type ℓT) (realize : Faces → T) (root : F)
    (move : (f : F) (w : Weight) (h : Faces)
      → PT.∥ (realize (put f w h) ≡ realize (put root w h)) ∥₁) where
    collect : (k : ℕ) (ys : Fin k → F) (ws : Fin k → Weight) (h : Faces)
      → PT.∥ (realize (stack k ys ws h) ≡ realize (put root (sum-weights k ws) h)) ∥₁
    collect zero _ _ h = PT.∣ cong realize (sym (put-null root h)) ∣₁
    collect (suc k) ys ws h = PT.rec PT.squash₁
      (λ p → PT.map (λ q → p
        ∙ cong realize (put-commute root (ys fzero) (sum-weights k (λ i → ws (fsuc i))) (ws fzero) h)
        ∙ q ∙ cong realize (put-sum root (ws fzero) (sum-weights k (λ i → ws (fsuc i))) h))
        (move (ys fzero) (ws fzero) (put root (sum-weights k (λ i → ws (fsuc i))) h)))
      (collect k (λ i → ys (fsuc i)) (λ i → ws (fsuc i)) (put (ys fzero) (ws fzero) h))

    single : Weight → Faces
    single w = put root w zero-faces

    generates : isFinSet F → (n : Faces)
      → PT.∥ (Σ[ w ∈ Weight ] realize n ≡ realize (single w)) ∥₁
    generates (k , finite) n = PT.rec PT.squash₁ enumerate finite
      where
      enumerate : F ≃ Fin k → PT.∥ (Σ[ w ∈ Weight ] realize n ≡ realize (single w)) ∥₁
      enumerate e = PT.map (λ p → sum-weights k ws , cong realize expand ∙ p)
        (collect k (invEq e) ws zero-faces)
        where
        ws : Fin k → Weight
        ws i = oriented (invEq e i) (n (invEq e i))
        inj : (a b : Fin k) → invEq e a ≡ invEq e b → a ≡ b
        inj a b p = sym (secEq e a) ∙ cong (fst e) p ∙ secEq e b
        at : (i : Fin k) → stack k (invEq e) ws zero-faces (invEq e i) ≡ n (invEq e i)
        at i = funExt λ q → inside k (invEq e) ws zero-faces inj i q
          ∙ cong (_∙ refl) (orient-involution (positive (invEq e i)) (n (invEq e i) q))
          ∙ sym (rUnit _)
        expand : n ≡ stack k (invEq e) ws zero-faces
        expand = funExt λ f → sym (subst
          (λ x → stack k (invEq e) ws zero-faces x ≡ n x) (retEq e f) (at (fst e f)))
