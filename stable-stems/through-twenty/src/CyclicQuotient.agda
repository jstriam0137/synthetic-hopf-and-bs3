{-# OPTIONS --safe --cubical --guardedness #-}
module CyclicQuotient where

-- A quotient of a chosen cyclic group of order dr by the d-fold
-- multiples. Its generator is the image of the original generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; inj-·sm)
open import Cubical.Data.Nat.Order using (_<_; <-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (toℕ-injective; fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isInjective; isSurjective; isInKer; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)

module By {G H : Group₀} (d r n : ℕ) (size : suc (suc d) · suc r ≡ suc n)
  (e : GroupEquiv (ℤGroup/ suc n) G) (f : GroupHom G H)
  (cover : isSurjective f)
  (kill : (x : fst G) → isInKer f (pos (suc (suc d)) ℤ[ G ]· x))
  (kernel : (x : fst G) → isInKer f x →
    T.∥ Σ[ y ∈ fst G ] pos (suc (suc d)) ℤ[ G ]· y ≡ x ∥₁) where
  module A = Chart n G e
  private
    module B = GroupStr (snd G)
    module C = GroupStr (snd H)
    m = suc (suc d)
    k = suc r
    b = fst f A.generator
    module P = Generated H b (suc d) (sym (homPresℤ· f A.generator (pos m)) ∙ kill A.generator)

    abstract
      cancel : (x : fst G) → isInKer f x → pos k ℤ[ G ]· x ≡ B.1g
      cancel x t = T.rec (B.is-set _ _) (λ { (v , q) →
        cong (pos k ℤ[ G ]·_) (sym q) ∙ sym (multiply G v k m)
        ∙ cong (λ j → pos j ℤ[ G ]· v) (·-comm k m ∙ size) ∙ A.period v }) (kernel x t)

      inj : isInjective P.hom
      inj (i , t) p = toℕ-injective {k = m} (inj-·sm {l = i} {m = r} {n = 0}
        (sym (<→mod≡id (i · k) (suc n) (subst (i · k <_) size (<-·ʳ {k = r}
          (<ᵗ→< {n = i} {m = m} t)))) ∙ A.detect (i · k)
          (cong (λ j → pos j ℤ[ G ]· A.generator) (·-comm i k)
            ∙ multiply G A.generator k i ∙ cancel _ (homPresℤ· f A.generator (pos i) ∙ p))))

      onto : isSurjective P.hom
      onto x = T.map (λ { (v , q) →
        let i = fst (invEq (fst e) v) in pos i ℤ[ ℤGroup/ m ]· fone ,
          homPresℤ· P.hom fone (pos i) ∙ cong (pos i ℤ[ H ]·_) (C.·IdR b)
          ∙ sym (homPresℤ· f A.generator (pos i)) ∙ cong (fst f) (A.generates v) ∙ q }) (cover x)

  chart : GroupEquiv (ℤGroup/ m) H
  chart = BijectionIsoToGroupEquiv (bijIso P.hom inj onto)

  marked : fst (fst chart) fone ≡ fst f A.generator
  marked = C.·IdR b
