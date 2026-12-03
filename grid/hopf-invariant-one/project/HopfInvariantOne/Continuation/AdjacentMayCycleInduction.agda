{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentMayCycleInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Continuation.AdjacentMayPairSupport as Support
import HopfInvariantOne.Continuation.FilteredCycleDescent as Filtered

private
  strip : (n : ℕ) {u v : ℕ} → n + u ≡ n + v → u ≡ v
  strip zero e = e
  strip (suc n) e = strip n (N.injSuc e)

  beyond : (P : ℕ → Type₀) → P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6
    → ((n : ℕ) → P (6 + n) → P (7 + n)) → (w : ℕ) → P w
  beyond P a b c d e f g s 0 = a
  beyond P a b c d e f g s 1 = b
  beyond P a b c d e f g s 2 = c
  beyond P a b c d e f g s 3 = d
  beyond P a b c d e f g s 4 = e
  beyond P a b c d e f g s 5 = f
  beyond P a b c d e f g s (suc (suc (suc (suc (suc (suc n)))))) = tail n
    where
    tail : (t : ℕ) → P (6 + t)
    tail zero = g
    tail (suc t) = s t (tail t)

module Subtract (X A G : AbGroup ℓ-zero) (actual : AbGroupHom X A) (leading : AbGroupHom X G)
  (u : X .fst) (exact : actual .fst u ≡ AbGroupStr.0g (A .snd)) where
  private
    module Z = AbGroupStr (X .snd)
    module H = AbGroupStr (A .snd)
    module M = AbGroupStr (G .snd)
  module At (x : X .fst) where
    rest = x Z.- u
    actual-rest : actual .fst rest ≡ actual .fst x
    actual-rest = IsGroupHom.pres· (actual .snd) x (Z.- u)
      ∙ cong (H._+_ (actual .fst x)) (IsGroupHom.presinv (actual .snd) u
        ∙ cong H.-_ exact ∙ GroupTheory.inv1g (AbGroup→Group A)) ∙ H.+IdR _
    drops : leading .fst x ≡ leading .fst u → leading .fst rest ≡ M.0g
    drops eq = IsGroupHom.pres· (leading .snd) x (Z.- u)
      ∙ cong₂ M._+_ eq (IsGroupHom.presinv (leading .snd) u) ∙ M.+InvR _

module At (d j : ℕ) (degree : d ≡ 3 · CF.twoPower j) where
  open Filtered.At d 1
  private
    module G₂ = A.Cohomology.Hg 2 1
    module G₆ = A.Cohomology.Hg 6 1
  off : (p : ℕ) → (suc p ≡ 2 → ⊥) → (suc p ≡ 6 → ⊥) → Trivial p → Trivial (suc p)
  off p low high trivial x = descend p trivial x
    (isContr→isProp (Support.At.off-weights d j degree p low high) _ _)

  module From (u : K.Cycles 2 .fst) (exact : actual 2 .fst u ≡ H.Hg.0g)
    (two : (a : A.FirstPagePositive 2 1 .fst) → (a ≡ G₂.0g) ⊎ (a ≡ leading 2 .fst u))
    (six : (x : K.Cycles 6 .fst) → leading 6 .fst x ≡ G₆.0g) where
    one : Trivial 1
    one = off 0 (λ h → N.znots (strip 1 h)) (λ h → N.znots (strip 1 h)) zero-weight
    weight-two : Trivial 2
    weight-two x = solve (two (leading 2 .fst x))
      where
      module D = Subtract.At (K.Cycles 2) H.Homology (A.FirstPagePositive 2 1)
        (actual 2) (leading 2) u exact x
      solve : (leading 2 .fst x ≡ G₂.0g) ⊎ (leading 2 .fst x ≡ leading 2 .fst u)
        → actual 2 .fst x ≡ H.Hg.0g
      solve (inl z) = descend 1 one x z
      solve (inr eq) = sym D.actual-rest ∙ descend 1 one D.rest (D.drops eq)

    weight-three : Trivial 3
    weight-three = off 2 (λ h → N.snotz (strip 2 h)) (λ h → N.znots (strip 3 h)) weight-two
    weight-four : Trivial 4
    weight-four = off 3 (λ h → N.snotz (strip 2 h)) (λ h → N.znots (strip 4 h)) weight-three
    weight-five : Trivial 5
    weight-five = off 4 (λ h → N.snotz (strip 2 h)) (λ h → N.znots (strip 5 h)) weight-four
    weight-six : Trivial 6
    weight-six x = descend 5 weight-five x (six x)

    all : (p : ℕ) → Trivial p
    all = beyond Trivial zero-weight one weight-two weight-three weight-four weight-five weight-six
      (λ n → off (6 + n) (λ h → N.snotz (strip 2 h)) (λ h → N.snotz (strip 6 h)))

    vanishing : isContr (H.Homology .fst)
    vanishing = all-classes (all d)
