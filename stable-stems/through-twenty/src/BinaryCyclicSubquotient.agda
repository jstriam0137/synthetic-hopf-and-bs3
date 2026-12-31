{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BinaryCyclicSubquotient where

-- A cyclic image contains at most one nonzero involution, even when
-- its own equality is undecidable. In the reverse direction, hitting
-- all doubles forces the kernel of a cyclic endomorphism to be binary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; ·-comm)
open import Cubical.Data.Nat.Order using (pred-≤-pred)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesCyclicImage using (module Argument)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open IsGroupHom

module At {C : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) C) where
  private module W = Chart n C e

  module Line {X G : Group₀} (i : GroupHom C G) (f : GroupHom X G)
    (two : (x : fst X) → Period 2 G (fst f x))
    (span : (x : fst X) → isInIm i (fst f x)) where
    private
      module A = GroupStr (snd G)
      module J = Argument.Given f f (λ _ p → p)
        (λ x → cong (fst f x A.·_) (sym (A.·IdR _)) ∙ two x)

    abstract
      bound : ImageBound 2 (fst f)
      bound = J.bound n (fst i W.generator) λ x → T.map
        (λ { (v , t) → let k , a = invEq (fst e) v in k ,
          pred-≤-pred (<ᵗ→< {n = k} {m = suc n} a) ,
          sym t ∙ cong (fst i) (sym (W.generates v)) ∙ homPresℤ· i W.generator (pos k) })
        (span x)

  private
    index = invEq (fst e)
    scale : ℕ → fst C → fst C
    scale k x = pos k ℤ[ C ]· x
    module A = GroupStr (snd C)

    cross : (x y : fst C) → scale (fst (index x)) y ≡ scale (fst (index y)) x
    cross x y = cong (scale k) (sym (W.generates y)) ∙ sym (multiply C W.generator k l)
      ∙ cong (λ j → scale j W.generator) (·-comm k l)
      ∙ multiply C W.generator l k ∙ cong (scale l) (W.generates x)
      where
      k = fst (index x)
      l = fst (index y)

  -- It suffices to hit a single multiple of the generator.
  abstract
    kernel : (f : GroupHom C C) (m : ℕ) → isInIm f (scale m W.generator) →
      (x : fst C) → isInKer f x → Period m C x
    kernel f m hit x zero = T.rec (A.is-set _ _) (λ { (v , t) →
      cong (scale m) (sym (W.generates x))
      ∙ sym (multiply C W.generator m k)
      ∙ cong (λ j → scale j W.generator) (·-comm m k)
      ∙ multiply C W.generator k m ∙ cong (scale k) (sym t)
      ∙ sym (homPresℤ· f v (pos k)) ∙ cong (fst f) (cross x v)
      ∙ homPresℤ· f x (pos (fst (index v)))
      ∙ cong (scale (fst (index v))) zero ∙ rUnitℤ· C (pos (fst (index v))) }) hit
      where
      k : ℕ
      k = fst (index x)
