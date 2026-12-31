{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicPrimaryLine where

-- For a cyclic group of order nm, m times the standard class
-- gives a distinguished copy of Cₙ consisting of all n-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _+_; _^_; ·-comm; inj-·sm)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order using (_<_; <-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective; fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; inverse; compose)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
import BinaryReach
open import FiniteKernelLift using (Family)

module With {G : Group₀} (a b k : ℕ) (e : GroupEquiv (ℤGroup/ suc k) G)
  (eq : (2 + a) · suc b ≡ suc k) where
  private
    module A = GroupStr (snd G)
    module V = Chart k G e
    n = 2 + a
    m = suc b
  C = ℤGroup/ n
  g = pos m ℤ[ G ]· V.generator

  abstract
    order : Period n G g
    order = sym (multiply G V.generator n m)
      ∙ cong (λ j → pos j ℤ[ G ]· V.generator) eq ∙ V.period _

  line : GroupHom C G
  line = Generated.hom G g (suc a) order

  abstract
    injective : isInjective line
    injective x t = toℕ-injective {k = n} (inj-·sm {l = fst x} {m = b} {n = 0}
      (sym (<→mod≡id (fst x · m) (suc k) small)
       ∙ V.detect (fst x · m) (multiply G _ (fst x) m ∙ t)))
      where
      small : fst x · m < suc k
      small = subst (fst x · m <_) eq (<-·ʳ {k = b} (<ᵗ→< {n = fst x} {m = n} (snd x)))

    cover : (x : fst G) → Period n G x → Σ[ i ∈ Fin n ] fst line i ≡ x
    cover x t = (pos j ℤ[ C ]· fone) , homPresℤ· line fone (pos j)
      ∙ cong (pos j ℤ[ G ]·_) (A.·IdR g)
      ∙ sym (multiply G V.generator j m)
      ∙ cong (λ d → pos d ℤ[ G ]· V.generator) (·-comm j m)
      ∙ multiply G V.generator m j ∙ cong (pos m ℤ[ G ]·_) (V.generates y) ∙ snd r
      where
      r : Σ[ v ∈ fst G ] pos m ℤ[ G ]· v ≡ x
      r = V.divide (suc a) m eq x t
      y : fst G
      y = fst r
      j : ℕ
      j = fst (invEq (fst e) y)

    member : (i : Fin n) → Period n G (fst line i)
    member i = send {n = n} line i (Chart.period (suc a) C idGroupEquiv i)

  family : Family n (fst G)
  family = fst line , isInjective→isMono line injective

  module At (odd : Inverse m 2) where
    private
      power : (r : ℕ) → Inverse m (2 ^ r)
      power zero = inverse m 1 1 0 refl
      power (suc r) = compose odd (power r)
    abstract
      reduce : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → Period n G x
      reduce r x t = sym (snd (power r) G (pos n ℤ[ G ]· x)
        (sym (multiply G x m n) ∙ cong (λ i → pos i ℤ[ G ]· x) (·-comm m n ∙ eq) ∙ V.period _))
        ∙ cong (pos (fst (power r)) ℤ[ G ]·_) (sym (multiply G x (2 ^ r) n)
          ∙ cong (λ i → pos i ℤ[ G ]· x) (·-comm (2 ^ r) n)
          ∙ multiply G x n (2 ^ r) ∙ cong (pos n ℤ[ G ]·_) t ∙ rUnitℤ· G (pos n))
        ∙ rUnitℤ· G _

      binary : (c : Comm G) {H : Group₀} (d : GroupHom G H) (r : ℕ) (x : fst H) →
        Period (2 ^ r) H x → isInIm d x → T.∥ Σ[ i ∈ Fin n ] fst d (fst line i) ≡ x ∥₁
      binary c d r x p h = T.rec T.squash₁ (λ { (v , t , l , z) →
        let i , q = cover v (reduce l v z) in T.∣ i , cong (fst d) q ∙ t ∣₁ })
        (BinaryReach.lift c d r x p h T.∣ k , V.period ∣₁)
