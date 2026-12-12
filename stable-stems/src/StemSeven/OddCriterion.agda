{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.StableSplit using (Period)
import StemSeven.Divisibility as D

private
  module StableOddUnit where
    -- Read the entire odd part of a stable class in a single residue.
    -- The sign and scale of the coordinate are fixed by the mixed candidate.
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    import StemSeven.OddCoordinate as C
    import StemSeven.OddUnit as U

    module On (K : Group₀) (mult : (n : ℕ) → IsGroupHom (snd K) (pos n ℤ[ K ]·_) (snd K))
      (ex : Period K 1920) (v : fst K) (det : D.On.Detects K v 240)
      (e : GroupEquiv (ℤGroup/ 15) (kerGroup {G = K} {H = K} ((pos 15 ℤ[ K ]·_) , mult 15))) where
      private
        module V = GroupStr (snd K)
        module M = C.On K mult ex v det
        module R = M.With e
        module T = U.For K R.χ R.kernel
      open R public using (χ; chart; one; read; kernel; killed)
      open T public using (Tests; Pass; complete; detects; proposition; listed; passes-one; unfold)
      residue = fst χ

-- Separate the finite unit test from the presentation of an
-- isomorphism carrying one to the specified element.
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)

private
  abstract
    assemble : (W B P T C : Type₀) → isProp W → isProp B → isProp P →
      (W → B) → (W → T) → (B → C) → (B → T → W) →
      (P → T) → (C → T → P) → W ≃ (B × P)
    assemble W B P T C pw pb pp upper tests close give forward back =
      propBiimpl→Equiv pw (isProp× pb pp)
        (λ w → upper w , back (close (upper w)) (tests w))
        (λ p → give (fst p) (forward (snd p)))

module On (K : Group₀) (mult : (n : ℕ) → IsGroupHom (snd K) (pos n ℤ[ K ]·_) (snd K))
  (ex : Period K 1920) (v : fst K) (det : D.On.Detects K v 240)
  (e : GroupEquiv (ℤGroup/ 15) (kerGroup {G = K} {H = K} ((pos 15 ℤ[ K ]·_) , mult 15))) where
  module R = StableOddUnit.On K mult ex v det e
  module Character (σ : fst K) (W B : Type₀) (pw : isProp W) (pb : isProp B)
    (bound : W → B) (tests : W → R.Tests σ)
    (close : B → pos 240 ℤ[ K ]· σ ≡ GroupStr.1g (snd K))
    (make : B → R.Tests σ → W) where
    abstract
      criterion : W ≃ (B × R.Pass σ)
      criterion = assemble W B (R.Pass σ) (R.Tests σ)
        (pos 240 ℤ[ K ]· σ ≡ GroupStr.1g (snd K))
        pw pb (R.proposition σ) bound tests close make (R.detects σ) (R.complete σ)
