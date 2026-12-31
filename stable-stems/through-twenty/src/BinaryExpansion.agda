{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryExpansion where

-- An exactness fragment G → H → D. Count distinct elements of H
-- from below using a kernel bound on the left and a finite family
-- in D on the right. Only the displayed elements of D have to lift.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; _^_; ·-identityˡ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period)
open import BoundedSuspension using (Bounded)
open import FiniteKernelLift using (Family)
open import BinaryAscent using (Lower; advance; through)
open import KernelLabels using (Reach)
import BinaryKernelBound
import BinaryReach

module Across {G H D : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
  (h : GroupHom H D) (vanish : (x : fst G) → isInKer h (fst f x))
  (onto : isSurjective h) (finite : Bounded H)
  (l k : ℕ) (a : Family l (fst D)) (p : (i : Fin l) → Period (2 ^ k) D (fst a i)) where
  private
    module V = BinaryKernelBound.At c f
    reach : (i : Fin l) → Reach h (fst a i)
    reach = λ i → BinaryReach.lift d h k _ (p i) (onto _) finite

  abstract
    lift-family : (n m : ℕ) → V.BoundAt n → Discrete (fst H) →
      Lower {G} (n · m) c → Lower {H} (m · l) d
    lift-family n m b eq u = advance c d f h vanish n m l b eq u a reach

    embed : (m : ℕ) → isInjective f → Discrete (fst G) →
      Lower {G} m c → Lower {H} (m · l) d
    embed m mono eq u = through c d f h vanish 1 m l (V.mono mono)
      (λ _ x y → compare (fst x) (fst y)) (subst (λ z → Lower {G} z c) (sym (·-identityˡ m)) u) a reach
      where
      compare : (x y : fst G) → Cubical.Relation.Nullary.Dec (fst f x ≡ fst f y)
      compare x y with eq x y
      ... | yes p = yes (cong (fst f) p)
      ... | no h₀ = no (λ p → h₀ (isInjective→isMono f mono p))
