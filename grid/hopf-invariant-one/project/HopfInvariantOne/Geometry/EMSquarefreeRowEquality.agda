{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeRowEquality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; _and_)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
open import Cubical.Relation.Nullary using (¬_)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; pos; unit)
open import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients using (equal; equal-self; equal-sound)
import HopfInvariantOne.Algebra.SquarefreeSlotIndices as L
import HopfInvariantOne.Geometry.EMSquarefreeSlotTable as Table

module At (l : ℕ) where
  module I = L.At l using (A; mask; to-row)
  module T = Table.At l using (δ; word; module R)
  private
    agrees : (u : Slot I.A) → T.word u ≡ I.mask u
    agrees unit = refl
    agrees (pos a) = refl
    left : (a b : Bool) → a and b ≡ true → a ≡ true
    left false b e = e
    left true b e = refl
    right : (a b : Bool) → a and b ≡ true → b ≡ true
    right false b e = Empty.rec (false≢true e)
    right true b e = e
  same : ∀ {s} (us : V.Vec (Slot I.A) s) → T.δ (I.to-row us) us ≡ true
  same V.[] = refl
  same (u V.∷ us) = cong₂ _and_ (cong (λ z → equal l z (I.mask u)) (agrees u) ∙ equal-self l (I.mask u)) (same us)
  sound : ∀ {s} (ms : T.R.Row s) (us : V.Vec (Slot I.A) s) → T.δ ms us ≡ true → ms ≡ I.to-row us
  sound V.[] V.[] e = refl
  sound (m V.∷ ms) (u V.∷ us) e = cong₂ V._∷_
    (sym (equal-sound l (T.word u) m (left (equal l (T.word u) m) (T.δ ms us) e)) ∙ agrees u)
    (sound ms us (right (equal l (T.word u) m) (T.δ ms us) e))
  different : ∀ {s} ms (us : V.Vec (Slot I.A) s) → ¬ (ms ≡ I.to-row us) → T.δ ms us ≡ false
  different ms us ne = cases (T.δ ms us) refl
    where
    cases : (b : Bool) → T.δ ms us ≡ b → b ≡ false
    cases false e = refl
    cases true e = Empty.rec (ne (sound ms us e))
