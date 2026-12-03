{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeBlockRoutes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false; false≢true; isSetBool)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.Empty as E
import Cubical.Data.FinData as F
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient using (module At)
open import HopfInvariantOne.Algebra.CosimplicialDifferential using (module Summation)

module With (b : ℕ) where
  Route : {n : ℕ} → Mask n → Type₀
  Route {zero} tt = Unit
  Route {suc n} (false , m) = Route m
  Route {suc n} (true , m) = F.Fin b × Route m
  assign : ∀ {n} (m : Mask n) → Route m → At.Slot n m → F.Fin b
  assign {zero} tt t (() , p)
  assign {suc n} (false , m) t (F.zero , p) = E.rec (false≢true p)
  assign {suc n} (false , m) t (F.suc j , p) = assign m t (j , p)
  assign {suc n} (true , m) t (F.zero , p) = t .fst
  assign {suc n} (true , m) t (F.suc j , p) = assign m (t .snd) (j , p)
  route : ∀ {n} (m : Mask n) → (At.Slot n m → F.Fin b) → Route m
  route {zero} tt f = tt
  route {suc n} (false , m) f = route m (λ x → f (F.suc (x .fst) , x .snd))
  route {suc n} (true , m) f = f (F.zero , refl) , route m (λ x → f (F.suc (x .fst) , x .snd))
  retract : ∀ {n} (m : Mask n) (q : Route m) → route m (assign m q) ≡ q
  retract {zero} tt tt = refl
  retract {suc n} (false , m) q = retract m q
  retract {suc n} (true , m) (j , q) = cong (j ,_) (retract m q)
  section′ : ∀ {n} (m : Mask n) (f : At.Slot n m → F.Fin b) x → assign m (route m f) x ≡ f x
  section′ {zero} tt f (() , p)
  section′ {suc n} (false , m) f (F.zero , p) = E.rec (false≢true p)
  section′ {suc n} (false , m) f (F.suc j , p) = section′ m (λ x → f (F.suc (x .fst) , x .snd)) (j , p)
  section′ {suc n} (true , m) f (F.zero , p) = cong f (Σ≡Prop (λ _ → isSetBool _ _) refl)
  section′ {suc n} (true , m) f (F.suc j , p) = section′ m (λ x → f (F.suc (x .fst) , x .snd)) (j , p)
  routes-iso : ∀ {n} (m : Mask n) → Iso (Route m) (At.Slot n m → F.Fin b)
  routes-iso m = iso′ where
    iso′ : Iso _ _
    Iso.fun iso′ = assign m
    Iso.inv iso′ = route m
    Iso.sec iso′ f = funExt (section′ m f)
    Iso.ret iso′ = retract m
  fold : ∀ {n} (m : Mask n) (V : AbGroup ℓ-zero) → (Route m → V .fst) → V .fst
  fold {zero} tt V f = f tt
  fold {suc n} (false , m) V f = fold m V f
  fold {suc n} (true , m) V f = Summation.sumFin V b (λ j → fold m V (λ q → f (j , q)))
