{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryDescent where

-- Transfer cardinal bounds along a homomorphism, and subtract
-- the cost of a detected family in the next term of a sequence.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import DyadicScale public using (doubles)
open import ReadPrimary using (Primary)
open import ThreeByThree using (send; Period)
open import BoundedSuspension using (Bounded)
open import FiniteKernelLift using (Family)
open import BinaryBounds using (Upper; Image; module Along)
import BinaryReach

module _ (G : Group₀) where
  abstract
    from-primary : (c : Comm G) (m : ℕ) → Bound m (Σ[ x ∈ fst G ] Primary G x) → Upper {G} m c
    from-primary c m small r l x = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (Torsion.scale G c (2 ^ r)) (cong fst (t i j p)) })
      (small l (λ j → fst (x j) , T.∣ r , doubles G r (fst (x j)) ∙ snd (x j) ∣₁))

module Step {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H) where
  open Along c d f public
  abstract
    inject : isInjective f → (m : ℕ) → Image m c f → Upper {G} m c
    inject mono m b r l a = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (Torsion.scale G c (2 ^ r)) (isInjective→isMono f mono (t i j p)) })
      (b r l a)

    via-mono : isInjective f → (m : ℕ) → Upper {H} m d → Upper {G} m c
    via-mono mono m b = inject mono m (via m b)

    detect : {D : Group₀} (h : GroupHom H D)
      (vanish : (x : fst G) → isInKer h (fst f x))
      (onto : isSurjective h) (finite : Bounded H)
      (m n k : ℕ) → Upper {H} (suc m · n) d →
      (a : Family (suc m) (fst D)) → ((i : Fin (suc m)) → Period (2 ^ k) D (fst a i)) → Image n c f
    detect h vanish onto finite m n k small a p = factor h vanish m n small a λ i →
      BinaryReach.lift d h k _ (p i) (onto _) finite
