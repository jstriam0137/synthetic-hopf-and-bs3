{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicComposition where

-- For a stable right factor, precomposition is additive even if
-- the left factor is unstable. Two marked cyclic charts therefore
-- reduce every composite to the single product of their generators.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; _∘∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.TwoValues using (module Cyclic)
open import StableStems.Range using (module Stem)
open import StablePrecomposition using (module StableRight)

module At (s k : ℕ) (Y : Pointed₀) (m n : ℕ)
  (e : GroupEquiv (ℤGroup/ (2 + m)) (π'Gr (suc (k + s)) Y))
  (f : GroupEquiv (ℤGroup/ (2 + n)) (Stem.G s k))
  (u : S₊∙ (Stem.dimension s k) →∙ Y) (v : Stem.Representative s k)
  (p : fst (fst e) (1 , tt) ≡ ∣ u ∣₂)
  (q : fst (fst f) (1 , tt) ≡ ∣ v ∣₂) where
  private
    module A = Cyclic m e ∣ u ∣₂ p
    module B = Cyclic n f ∣ v ∣₂ q
    a = A.coefficient
    b = B.coefficient
    G = π'Gr (Stem.index s k) Y
    right = StableRight.precompose s k v Y

  abstract
    evaluate : (x : S₊∙ (Stem.dimension s k) →∙ Y) (y : Stem.Representative s k) →
      ∣ x ∘∙ y ∣₂ ≡ pos (b ∣ y ∣₂) ℤ[ G ]· (pos (a ∣ x ∣₂) ℤ[ G ]· ∣ u ∘∙ v ∣₂)
    evaluate x y = let left = π'∘∙Hom (Stem.index s k) x in
      cong (fst left) (B.expand ∣ y ∣₂) ∙ homPresℤ· left ∣ v ∣₂ (pos (b ∣ y ∣₂))
        ∙ cong (pos (b ∣ y ∣₂) ℤ[ G ]·_)
          (cong (fst right) (A.expand ∣ x ∣₂) ∙ homPresℤ· right ∣ u ∣₂ (pos (a ∣ x ∣₂)))

    vanishes : ∣ u ∘∙ v ∣₂ ≡ 1π' (suc (Stem.index s k)) →
      (x : S₊∙ (Stem.dimension s k) →∙ Y) (y : Stem.Representative s k) →
      ∣ x ∘∙ y ∣₂ ≡ 1π' (suc (Stem.index s k))
    vanishes h x y = evaluate x y ∙ cong (pos (b ∣ y ∣₂) ℤ[ G ]·_)
      (cong (pos (a ∣ x ∣₂) ℤ[ G ]·_) h ∙ rUnitℤ· G (pos (a ∣ x ∣₂)))
      ∙ rUnitℤ· G (pos (b ∣ y ∣₂))
