{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicTests where

-- For a homomorphism from a finite cyclic group, check that every
-- nonzero element has a multiple on one of two specified axes.
-- The finite search is only on residues. No equality test on G is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool.Base using (Bool; true; false; Bool→Type)
open import Cubical.Data.Nat using (ℕ; suc; _≡ᵇ_; ≡ᵇ→≡; _·_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isMono; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Residues using (all; each; reduce)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.CyclicPower using (module Generated)

module Test (d : ℕ) (a b : Fin (suc d)) where
  private
    N = suc d

    factor : (i : ℕ) → ℕ → ℕ
    factor i 0 = 0
    factor i (suc k) with ((suc k · i) mod N) ≡ᵇ fst a | ((suc k · i) mod N) ≡ᵇ fst b
    ... | true | _ = suc k
    ... | false | true = suc k
    ... | false | false = factor i k

    multiple : ℕ → ℕ
    multiple i = (factor i d · i) mod N

    which : ℕ → Bool
    which i = multiple i ≡ᵇ fst a

    select : Bool → Fin N
    select true = a
    select false = b

    valid : ℕ → Bool
    valid i = multiple (suc i) ≡ᵇ fst (select (which (suc i)))

  Covers : Type₀
  Covers = Bool→Type (all d valid)

  module For (cover : Covers) {G : Group₀} (f : GroupHom (ℤGroup/ N) G)
    (first : ¬ (fst f a ≡ GroupStr.1g (snd G)))
    (second : ¬ (fst f b ≡ GroupStr.1g (snd G))) where
    private
      nz : (t : Bool) → ¬ (fst f (select t) ≡ GroupStr.1g (snd G))
      nz true = first
      nz false = second

      abstract
        hits : (i : Fin d) → pos (factor (suc (fst i)) d) ℤ[ ℤGroup/ N ]·
          (suc (fst i) , snd i) ≡ select (which (suc (fst i)))
        hits i = toℕ-injective {k = N} (reduce d (suc (fst i) , snd i) (factor (suc (fst i)) d)
          ∙ ≡ᵇ→≡ (each d valid cover i))

        inject : isInjective f
        inject (0 , _) _ = toℕ-injective {k = N} refl
        inject (suc i , p) q = Empty.rec (nz (which (suc i))
          (sym (cong (fst f) (hits (i , p))) ∙ homPresℤ· f (suc i , p) z
            ∙ cong (z ℤ[ G ]·_) q ∙ rUnitℤ· G z))
          where
          z : ℤ
          z = pos (factor (suc i) d)

    abstract
      mono : isMono f
      mono = isInjective→isMono f inject

    chart : Bound N (fst G) → GroupEquiv (ℤGroup/ N) G
    chart bound = (fst f , finite-equivalence (GroupStr.is-set (snd G)) bound (fst f) mono) , snd f

module Test24 = Test 23 (8 , tt) (12 , tt)
module Test6 = Test 5 (3 , tt) (4 , tt)

abstract
  covers24 : Test24.Covers
  covers24 = tt

  covers6 : Test6.Covers
  covers6 = tt

-- Join the two marked elements into a single generator. The choices
-- of residues 3 and 4 recover the given marks with their original signs.
module Six (G : Group₀) (comm : Comm G) (x y : fst G)
  (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (three : pos 3 ℤ[ G ]· y ≡ GroupStr.1g (snd G)) where
  private
    module A = GroupStr (snd G)
    split : (n : ℕ) → pos n ℤ[ G ]· (x A.· y) ≡ (pos n ℤ[ G ]· x) A.· (pos n ℤ[ G ]· y)
    split n = IsGroupHom.pres· (snd (Torsion.scale G comm n)) x y
    even : (n : ℕ) → pos (n · 2) ℤ[ G ]· x ≡ A.1g
    even n = multiply G x n 2 ∙ cong (pos n ℤ[ G ]·_) two ∙ rUnitℤ· G (pos n)

  sum = x A.· y

  abstract
    period : pos 6 ℤ[ G ]· sum ≡ A.1g
    period = split 6 ∙ cong₂ A._·_ (even 3)
      (multiply G y 2 3 ∙ cong (pos 2 ℤ[ G ]·_) three ∙ rUnitℤ· G (pos 2)) ∙ A.·IdR _

  open Generated G sum 5 period public using (hom)

  abstract
    at-one : fst hom (1 , tt) ≡ sum
    at-one = A.·IdR _

    at-three : fst hom (3 , tt) ≡ x
    at-three = split 3 ∙ cong₂ A._·_ (cong (x A.·_) two ∙ A.·IdR _) three ∙ A.·IdR _

    at-four : fst hom (4 , tt) ≡ y
    at-four = split 4 ∙ cong₂ A._·_ (even 2) (cong (y A.·_) three ∙ A.·IdR _) ∙ A.·IdL _

  module Detected (nx : ¬ (x ≡ A.1g)) (ny : ¬ (y ≡ A.1g)) where
    open Test6.For covers6 hom (λ p → nx (sym at-three ∙ p))
      (λ p → ny (sym at-four ∙ p)) public using (mono; chart)

    -- The nonzero 3-torsion consists of y and its double. This is
    -- useful for cosets known to avoid zero.
    abstract
      unique : Bound 6 (fst G) → (z : fst G) → pos 3 ℤ[ G ]· z ≡ A.1g →
        ¬ (z ≡ A.1g) → ¬ (z ≡ y A.· y) → y ≡ z
      unique small z killed nz nd = cases i (homPresℤ· hom i (pos 4)
        ∙ cong (pos 4 ℤ[ G ]·_) (secEq (fst (chart small)) z)
        ∙ cong (z A.·_) killed ∙ A.·IdR _)
        where
        i : Fin 6
        i = invEq (fst (chart small)) z

        zero : fst hom (0 , tt) ≡ z → y ≡ z
        zero p = Empty.rec (nz (sym p ∙ IsGroupHom.pres1 (snd hom)))

        double : fst hom (2 , tt) ≡ z → y ≡ z
        double p = Empty.rec (nd (sym p ∙ IsGroupHom.pres· (snd hom) (4 , tt) (4 , tt)
          ∙ cong₂ A._·_ at-four at-four))

        cases : (j : Fin 6) → fst hom (pos 4 ℤ[ ℤGroup/ 6 ]· j) ≡ z → y ≡ z
        cases (0 , _) = zero
        cases (1 , _) = λ p → sym at-four ∙ p
        cases (2 , _) = double
        cases (3 , _) = zero
        cases (4 , _) = λ p → sym at-four ∙ p
        cases (5 , _) = double
