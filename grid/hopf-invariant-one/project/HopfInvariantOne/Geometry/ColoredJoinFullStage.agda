{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinFullStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_; prodIso)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Join.Base using (join)
open import Cubical.HITs.Join.Properties using (joinPushout-iso-join; Iso→joinIso)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton

-- Stage numbers count vertices: the full skeleton starts at length ps.
data Full : List Type₀ → ℕ → Type₁ where
  empty-full : {s : ℕ} → Full [] s
  add-full : {s : ℕ} {P : Type₀} {ps : List Type₀}
    → Full ps s → Full (P ∷ ps) (suc s)

next : ∀ {ps s} → Full ps s → Full ps (suc s)
next empty-full = empty-full
next (add-full h) = add-full (next h)

at-length : (ps : List Type₀) → Full ps (length ps)
at-length [] = empty-full
at-length (P ∷ ps) = add-full (at-length ps)

private
  module AddStable (A : Sequence) (P : Type₀) (s : ℕ)
    (lower : isEquiv (step A s)) (upper : isEquiv (step A (suc s))) where
    module X = Add A P
    lower-step : Stage A s ≃ Stage A (suc s)
    lower-step = step A s , lower
    upper-step : Stage A (suc s) ≃ Stage A (suc (suc s))
    upper-step = step A (suc s) , upper
    side = isoToEquiv (prodIso (equivToIso lower-step) (idIso {A = P}))
    comparison = pushoutIso (X.left s) snd (X.left (suc s)) snd side upper-step (idEquiv P) refl refl
    triangle : (u : X.space (suc s)) → X.inclusion (suc s) u ≡ Iso.fun comparison u
    triangle (inl a) = refl
    triangle (inr p) = refl
    triangle (push (a , p) i) j = doubleCompPath-filler refl (push (step A s a , p)) refl j i
    preserves : isEquiv (X.inclusion (suc s))
    preserves = subst isEquiv (sym (funExt triangle)) (isoToIsEquiv comparison)

  module FullStep (A : Sequence) (P : Type₀) (s : ℕ) (stable : isEquiv (step A s)) where
    module X = Add A P
    E : Stage A s ≃ Stage A (suc s)
    E = step A s , stable
    flatten = pushoutIso (X.left s) snd fst snd
      (idEquiv (Stage A s × P)) (invEquiv E) (idEquiv P)
      (funExt λ z → retEq E (z .fst)) refl
    as-join : Iso (X.space (suc s)) (join (Stage A s) P)
    as-join = compIso flatten (joinPushout-iso-join (Stage A s) P)

stable : (ps : List Type₀) (s : ℕ) → Full ps s → isEquiv (step (skeleton ps) s)
stable [] s empty-full = isoToIsEquiv (iso _ (λ ()) (λ ()) (λ ()))
stable (P ∷ ps) (suc s) (add-full h) =
  AddStable.preserves (skeleton ps) P s (stable ps s h) (stable ps (suc s) (next h))

iterated : List Type₀ → Type₀
iterated [] = ⊥
iterated (P ∷ ps) = join (iterated ps) P

full-iso : (ps : List Type₀) (s : ℕ) → Full ps s → Iso (Stage (skeleton ps) s) (iterated ps)
full-iso [] s empty-full = idIso
full-iso (P ∷ ps) (suc s) (add-full h) =
  compIso (FullStep.as-join (skeleton ps) P s (stable ps s h))
    (Iso→joinIso (full-iso ps s h) idIso)

last-iso : (ps : List Type₀) → Iso (Stage (skeleton ps) (length ps)) (iterated ps)
last-iso ps = full-iso ps (length ps) (at-length ps)
