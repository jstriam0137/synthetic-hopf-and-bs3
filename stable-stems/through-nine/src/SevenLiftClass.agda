{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLiftClass where

-- σ′ is the same generator as in SevenDescent. Right composition
-- by η₁₅ carries the extra eighth-stem class to the ninth diagonal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedEtaChain using (η₃)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TwoRims using (eta-cube)
open import UnstableClient using (thirteen-six; fourteen-seven)
open import StableStems.ClassicalLow using (first; first-at-one)
import StableStems.Range as Range

η : (k : ℕ) → S₊∙ (4 + k) →∙ S₊∙ (3 + k)
η 0 = η₃
η (suc k) = suspMap (3 + k) (η k)

private
  open IsGroupHom
  A = π'Gr 12 (S₊∙ 6)
  B = π'Gr 13 (S₊∙ 7)
  E = suspMapπ'Hom {A = S₊∙ 6} 12
  module A = Chart 59 A thirteen-six
  module B = Chart 119 B fourteen-seven
  module D = Chart 1 (π'Gr 15 (S₊∙ 15)) (first 12)

σ′ : π' 14 (S₊∙ 7)
σ′ = B.generator

a : π' 16 (S₊∙ 7)
a = T.map (_∘∙ η 12) (T.map (_∘∙ η 11) σ′)

private
  abstract
    twice : (x : π' 15 (S₊∙ 7)) →
      pos 2 ℤ[ π'Gr 15 (S₊∙ 7) ]· T.map (_∘∙ η 12) x ≡ 1π' 16
    twice = T.elim (λ _ → T.isSetPathImplicit) λ f →
      sym (homPresℤ· (π'∘∙Hom 15 f) T.∣ η 12 ∣₂ (pos 2))
      ∙ cong (fst (π'∘∙Hom 15 f)) (D.period T.∣ η 12 ∣₂)
      ∙ pres1 (snd (π'∘∙Hom 15 f))

    unique : {G : Group₀} (e : GroupEquiv (ℤGroup/ 2) G) (y : fst G) →
      fst (fst e) (1 , tt) ≡ y → (x : fst G) → (x ≡ GroupStr.1g (snd G) → ⊥) → x ≡ y
    unique {G} e y p x nz = sym (secEq (fst e) x)
      ∙ ℤ/2-elim {A = λ i → (fst (fst e) i ≡ GroupStr.1g (snd G) → ⊥) → fst (fst e) i ≡ y}
        (λ no → Empty.rec (no (pres1 (snd e)))) (λ _ → p) (invEq (fst e) x)
        (λ z → nz (sym (secEq (fst e) x) ∙ z))

  module Three = Range.Stem 3
  cube : (k : ℕ) → S₊∙ (8 + k) →∙ S₊∙ (5 + k)
  cube k = η (2 + k) ∘∙ (η (3 + k) ∘∙ η (4 + k))

  raise : (k : ℕ) → S₊∙ (8 + k) →∙ S₊∙ (5 + k)
  raise 0 = cube 0
  raise (suc k) = suspMap (7 + k) (raise k)

  abstract
    raised : (k : ℕ) → raise k ≡ cube k
    raised 0 = refl
    raised (suc k) = cong (suspMap (7 + k)) (raised k)
      ∙ suspend-composite-at (5 + k) (7 + k) (η (2 + k)) (η (3 + k) ∘∙ η (4 + k))
      ∙ cong (η (3 + k) ∘∙_) (suspend-composite-at (6 + k) (7 + k) (η (3 + k)) (η (4 + k)))

    survives : (k : ℕ) → T.∣ Three.suspend (cube 0) k ∣₂ ≡ GroupStr.1g (snd (Three.G k)) → ⊥
    survives k p = eta-cube (sym (retEq (fst (Three.stabilize k)) T.∣ cube 0 ∣₂)
      ∙ cong (invEq (fst (Three.stabilize k))) (Three.on-representative (cube 0) k
        ∙ p ∙ sym (pres1 (snd (Three.stabilize k))))
      ∙ retEq (fst (Three.stabilize k)) (1π' 8))

η³ : π' 16 (S₊∙ 13)
η³ = T.∣ η 10 ∘∙ (η 11 ∘∙ η 12) ∣₂

abstract
  missed : (x : fst A) → fst E x ≡ σ′ → ⊥
  missed x p = snotz (B.detect 60 (cong (pos 60 ℤ[ B ]·_) (sym p)
    ∙ sym (homPresℤ· E x (pos 60)) ∙ cong (fst E) (A.period x) ∙ pres1 (snd E)))

  identify : (x : π' 14 (S₊∙ 13)) → (x ≡ 1π' 14 → ⊥) → x ≡ T.∣ η 10 ∣₂
  identify = unique (first 10) T.∣ η 10 ∣₂ (first-at-one 10)

  nonzero : η³ ≡ 1π' 16 → ⊥
  nonzero p = survives 8 (cong T.∣_∣₂ (raised 8) ∙ p)

  two : pos 2 ℤ[ π'Gr 15 (S₊∙ 7) ]· a ≡ 1π' 16
  two = twice (T.map (_∘∙ η 11) σ′)
