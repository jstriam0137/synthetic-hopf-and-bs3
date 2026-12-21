{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicDouble where

-- A cyclic quotient with a return map hitting twice a generator.
-- Only the central involution can die, and the same involution
-- accounts for the entire kernel of the return map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

module At {X B : Group₀} (k m : ℕ) (size : 2 · m ≡ suc k)
    (e : GroupEquiv (ℤGroup/ suc k) X)
    (f : GroupHom X B) (onto : isSurjective f) (h : GroupHom B X)
    (hit : isInIm h (pos 2 ℤ[ X ]· Chart.generator k X e)) where
  private
    module G = GroupStr (snd X)
    module V = GroupStr (snd B)
    module C = Chart k X e
    g = compGroupHom f h
    a = C.generator
    scalar : ℕ → fst X → fst X
    scalar n x = pos n ℤ[ X ]· x
    i : fst X → ℕ
    i x = fst (invEq (fst e) x)

    abstract
      swap : (n r : ℕ) (z : fst X) → scalar n (scalar r z) ≡ scalar r (scalar n z)
      swap n r z = sym (multiply X z n r) ∙ cong (λ j → scalar j z) (·-comm n r)
        ∙ multiply X z r n

      exchange : (z w : fst X) → scalar (i z) (fst g w) ≡ scalar (i w) (fst g z)
      exchange z w = cong (scalar (i z)) (cong (fst g) (sym (C.generates w)) ∙ homPresℤ· g a (pos (i w)))
        ∙ swap (i z) (i w) (fst g a)
        ∙ cong (scalar (i w)) (sym (homPresℤ· g a (pos (i z))) ∙ cong (fst g) (C.generates z))

      twice : (z : fst X) → isInKer g z → scalar 2 z ≡ G.1g
      twice z q = T.rec (G.is-set _ _) (λ { (v , t) → T.rec (G.is-set _ _)
        (λ { (w , p) → cong (scalar 2) (sym (C.generates z)) ∙ swap 2 (i z) a
          ∙ cong (scalar (i z)) (sym (cong (fst h) p ∙ t)) ∙ exchange z w
          ∙ cong (scalar (i w)) q ∙ rUnitℤ· X _ }) (onto v) }) hit

    y = scalar m a
    Cases : fst X → Type₀
    Cases z = (z ≡ G.1g) ⊎ (z ≡ y)

    zero : scalar 2 y ≡ G.1g
    zero = sym (multiply X a 2 m) ∙ cong (λ n → scalar n a) size ∙ C.period _

    multiple : (n : ℕ) → Cases (scalar n y)
    multiple 0 = inl refl
    multiple (suc n) with multiple n
    ... | inl p = inr (cong (y G.·_) p ∙ G.·IdR _)
    ... | inr p = inl (cong (y G.·_) (p ∙ sym (G.·IdR _)) ∙ zero)

    abstract
      classify : (z : fst X) → isInKer g z → Cases z
      classify z q = let (u , t) = C.divide 1 m size z (twice z q)
        in subst Cases (swap (i u) m a ∙ cong (scalar m) (C.generates u) ∙ t) (multiple (i u))

  mark = fst f y

  abstract
    kernel : (x : fst B) → isInKer h x → T.∥ (x ≡ V.1g) ⊎ (x ≡ mark) ∥₁
    kernel x q = T.map (λ { (z , p) → Sum.rec
      (λ r → inl (sym p ∙ cong (fst f) r ∙ pres1 (snd f)))
      (λ r → inr (sym p ∙ cong (fst f) r)) (classify z (cong (fst h) p ∙ q)) }) (onto x)

    injects : ¬ (mark ≡ V.1g) → isInjective f
    injects nz z q = Sum.rec (λ p → p) (λ p → Empty.rec (nz (cong (fst f) (sym p) ∙ q)))
      (classify z (cong (fst h) q ∙ pres1 (snd h)))
