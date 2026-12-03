{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinSkeleton where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib∙)

-- Index zero denotes the empty (-1)-skeleton.
record Sequence : Type₁ where
  field
    Stage : ℕ → Type₀
    step : (s : ℕ) → Stage s → Stage (suc s)
open Sequence public

empty-sequence : Sequence
empty-sequence .Stage s = ⊥
empty-sequence .step s = Empty.rec

module Add (A : Sequence) (P : Type₀) where
  left : (s : ℕ) → Stage A s × P → Stage A (suc s)
  left s z = step A s (fst z)
  space : ℕ → Type₀
  space zero = ⊥
  space (suc s) = Pushout (left s) snd
  inclusion : (s : ℕ) → space s → space (suc s)
  inclusion zero = Empty.rec
  inclusion (suc s) (inl a) = inl (step A (suc s) a)
  inclusion (suc s) (inr p) = inr p
  inclusion (suc s) (push (a , p) i) = push (step A s a , p) i
  sequence : Sequence
  sequence .Stage = space
  sequence .step = inclusion

add = Add.sequence

skeleton : List Type₀ → Sequence
skeleton [] = empty-sequence
skeleton (p ∷ ps) = add (skeleton ps) p

record Relative (A : Sequence) (s : ℕ) (Z : Pointed₀) : Type₀ where
  field
    value : Stage A (suc s) → typ Z
    null : (a : Stage A s) → pt Z ≡ value (step A s a)
open Relative public

on-layer : ∀ {A s Z} → Relative A s Z → cofib∙ (step A s) →∙ Z
on-layer {Z = Z} u .fst (inl tt) = pt Z
on-layer u .fst (inr a) = value u a
on-layer u .fst (push a i) = null u a i
on-layer u .snd = refl

module Keep (A : Sequence) (P : Type₀) (s : ℕ) (Z : Pointed₀) (u : Relative A s Z) where
  module X = Add A P
  project-at : (d : ℕ) → Relative A d Z → X.space (suc d) → typ Z
  project-at d v (inl a) = value v a
  project-at d v (inr p) = pt Z
  project-at d v (push (a , p) i) = null v a (~ i)
  project = project-at s u
  private
    contract : (d : ℕ) (v : Relative A d Z)
      (x : X.space d) → pt Z ≡ project-at d v (X.inclusion d x)
    contract zero v ()
    contract (suc d) v (inl a) = null v a
    contract (suc d) v (inr p) = refl
    contract (suc d) v (push (a , p) i) j = null v (step A d a) (j ∧ ~ i)
  track : Relative X.sequence s Z
  value track = project
  null track = contract s u

module Cone (A : Sequence) (P : Type₀) (s : ℕ) (Z Y : Pointed₀)
  (u : Relative A s Z) (letter : P → typ Z → pt Y ≡ pt Y)
  (based : (p : P) → refl ≡ letter p (pt Z)) where
  module X = Add A P
  project : X.space (suc (suc s)) → typ Y
  project (inl a) = pt Y
  project (inr p) = pt Y
  project (push (a , p) i) = letter p (value u a) i
  track : Relative X.sequence (suc s) Y
  value track = project
  null track (inl a) = refl
  null track (inr p) = refl
  null track (push (a , p) i) j = (based p ∙ cong (letter p) (null u a)) j i
