{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectionConsequences where

-- Translate the marked spectrum calculation back to ordinary spheres,
-- powers of the suspension unit, and the low-dimensional odd summand.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; propBiimpl→Equiv)
open import Cubical.Data.Nat using (ℕ; ·-identityʳ; isSetℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Residues using (reduce)
open import StemSeven.SeventhStem using (K; G; AtOne; Order; stabilize)
open import StemSeven.Stable using (from-spectrum; bridge; comparison-path)
open import BS3Seventh using (projection; σ; extension-criterion; module Calculation)
open import BS3OctonionicExtension using (Extension)
open import BS3LoopClass using (loop-projection; stable)
import StableStems.SeventhRange as R
import OddOctonionClient as Low

private
  one : Fin 240
  one = 1 , tt

  module Mark (B : Group₀) (x : fst B) (t : AtOne B x) where
    e = fst t
    m = fst (fst e)
    zero = GroupStr.1g (snd B)
    v : ℕ → Fin 240
    v k = pos k ℤ[ ℤGroup/ 240 ]· one
    abstract
      read : (k : ℕ) → fst (v k) ≡ k mod 240
      read k = reduce 239 one k ∙ cong (_mod 240) (·-identityʳ k)

      power : (k : ℕ) → m (v k) ≡ pos k ℤ[ B ]· x
      power k = homPresℤ· (GroupEquiv→GroupHom e) one (pos k) ∙ cong (pos k ℤ[ B ]·_) (snd t)

      divides : (k : ℕ) → pos k ℤ[ B ]· x ≡ zero → k mod 240 ≡ 0
      divides k p = sym (read k) ∙ cong fst (sym (retEq (fst e) (v k))
        ∙ cong (invEq (fst e)) (power k ∙ p ∙ sym (IsGroupHom.pres1 (snd e)))
        ∙ retEq (fst e) (0 , tt))

      vanishes : (k : ℕ) → k mod 240 ≡ 0 → pos k ℤ[ B ]· x ≡ zero
      vanishes k p = sym (power k)
        ∙ cong m (toℕ-injective {k = 240} {fj = v k} {fk = (0 , tt)} (read k ∙ p))
        ∙ IsGroupHom.pres1 (snd e)

module For (generator : AtOne K σ) where
  module Odd = Low.Generated (fst Low.low-test generator)

  abstract
    order : Order 240 σ
    order = Calculation.period-240 σ , Mark.divides K σ generator

    extensions : (k : ℕ) → T.∥ Extension k ∥₁ ≃ (k mod 240 ≡ 0)
    extensions k = propBiimpl→Equiv T.squash₁ (isSetℕ _ _)
      (λ h → snd order k (invEq (extension-criterion k) h))
      (λ p → fst (extension-criterion k) (Mark.vanishes K σ generator k p))

    loop-generator : AtOne K (stabilize loop-projection)
    loop-generator = fst generator , snd generator ∙ stable

    at-nine : AtOne G ST.∣ R.projection 0 ∣₂
    at-nine = from-spectrum (fst generator) ,
      cong (invEq (fst bridge)) (snd generator ∙ sym (comparison-path projection))
        ∙ retEq (fst bridge) _

    at-sphere : (k : ℕ) → AtOne (R.R.G k) ST.∣ R.projection k ∣₂
    at-sphere k = compGroupEquiv {F = ℤGroup/ 240} {G = G} {H = R.R.G k}
      (fst at-nine) (R.R.stabilize k) ,
      cong (fst (fst (R.R.stabilize k))) (snd at-nine) ∙ R.projection-stabilizes k
