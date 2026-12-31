{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InvolutionScalar where

-- An integer annihilating one nonzero involution annihilates
-- every involution, even in a different group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)

module At {G H : Group₀} (x : fst G) (y : fst H) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

  module With (nz : ¬ (x ≡ A.1g))
    (p : pos 2 ℤ[ G ]· x ≡ A.1g) (q : pos 2 ℤ[ H ]· y ≡ B.1g) where
    private
      abstract
        positive : (n : ℕ) → pos n ℤ[ G ]· x ≡ A.1g → pos n ℤ[ H ]· y ≡ B.1g
        positive zero h = refl
        positive (suc zero) h = Empty.rec (nz (sym (A.·IdR x) ∙ h))
        positive (suc (suc n)) h = (B.·Assoc y y _ ∙
          cong (B._· (pos n ℤ[ H ]· y)) (sym (cong (y B.·_) (B.·IdR y)) ∙ q)
          ∙ B.·IdL _) ∙ positive n (sym (A.·Assoc x x _ ∙
          cong (A._· (pos n ℤ[ G ]· x)) (sym (cong (x A.·_) (A.·IdR x)) ∙ p)
          ∙ A.·IdL _) ∙ h)

    abstract
      transfer : (z : ℤ) → z ℤ[ G ]· x ≡ A.1g → z ℤ[ H ]· y ≡ B.1g
      transfer (pos n) = positive n
      transfer (negsuc n) h = ℤ·-negsuc H n y ∙ cong B.inv
        (positive (suc n) (sym (GroupTheory.invInv G _) ∙ cong A.inv (sym (ℤ·-negsuc G n x) ∙ h)
        ∙ GroupTheory.inv1g G)) ∙ GroupTheory.inv1g H
