{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryPairLower where

-- A lower bound from two lifted generators.  Both may acquire
-- larger orders downstairs, so this does not assume a splitting.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; _+_; _^_)
open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
open import Cubical.Data.Fin.Base using (Fin; fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (Period)
open import FiniteKernelLift using (Family; chart)
open import KernelLabels using (Reach; restricted; widen)
open import BinaryAscent using (Lower)
import CyclicAxes

module By {G H : Group₀} (c : Comm G) (f : GroupHom G H) (m n : ℕ)
    (e : GroupEquiv (DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))) H) where
  module A = CyclicAxes.With m n e
  private
    b = chart (2 + m) (2 + n) (fst e)
    module At (x y : fst G) (u : fst f x ≡ A.left) (v : fst f y ≡ A.right)
        (r s : ℕ) (p : Period (2 ^ r) G x) (q : Period (2 ^ s) G y) where
      t = r + s
      h = restricted c f t
      module L = A.Lifts h (x , widen G r t ≤SumLeft x p) (y , widen G s t ≤SumRight y q) u v
      abstract
        family : Family ((2 + m) · (2 + n)) (fst (Torsion.group G c (2 ^ t)))
        family = (λ i → L.choose (fst b i)) , λ {i} {j} d →
          snd b (sym (L.section (fst b i)) ∙ cong (fst h) d ∙ L.section (fst b j))

  abstract
    result : Reach f A.left → Reach f A.right → Lower {G} ((2 + m) · (2 + n)) c
    result = T.map2 λ { (x , u , r , p) (y , v , s , q) → r + s , At.family x y u v r s p q }

abstract
  kernel : {G H : Group₀} (c : Comm G) (f : GroupHom G H) →
    ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → x ≡ GroupStr.1g (snd G)) →
    (r : ℕ) → Bound 1 (Ker (restricted c f r))
  kernel {G} c f mono r l a = T.∣ (λ _ → fzero) , (λ i j _ →
    kerGroup≡ (restricted c f r) (kerGroup≡ (Torsion.scale G c (2 ^ r))
      (mono r _ (snd (fst (a i))) (snd (a i)) ∙ sym (mono r _ (snd (fst (a j))) (snd (a j)))))) ∣₁
