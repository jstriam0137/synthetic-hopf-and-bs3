{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthTorsion where

-- The odd summand before the sixth suspension has at most nine
-- elements. The relative James class gives a nonzero point in it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; Ker; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; idGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound)
open import StemThree.GroupImageBound using (extension)
open import StemThree.CyclicPower using (module Generated)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₅; E₆)
open import TenthSplit using (Odd; odd-bound)
open import JamesAxisSeparation using (eight; separated; survives)
open import JamesRelativeAxis using (lifts)
open import FiveImage using (read)
open import TenthImage using (E₄)
import JamesOddLower
import TenthOddCriterion
import CyclicTests
import SixthCyclic
import FifthInjection

module Nine = Torsion (A 5) (π'-comm 13 {A = S₊∙ 5}) 9
B = Nine.group
forget : GroupHom B (A 5)
forget = fst , makeIsGroupHom (λ _ _ → refl)

private
  open IsGroupHom
  send = compGroupHom forget to-seven
  module G = GroupStr (snd (A 7))
  module U = GroupStr (snd B)

abstract
  three : (b : fst B) → pos 3 ℤ[ A 7 ]· fst send b ≡ G.1g
  three b = sym (snd (inverse 3 8 2 5 refl) (A 7) y torsion)
    ∙ cong (pos 2 ℤ[ A 7 ]·_) (sym (multiply (A 7) (fst send b) 8 3)
      ∙ TenthOddCriterion.period _) ∙ rUnitℤ· (A 7) (pos 2)
    where
    y : fst (A 7)
    y = pos 3 ℤ[ A 7 ]· fst send b
    torsion : pos 3 ℤ[ A 7 ]· y ≡ G.1g
    torsion = sym (multiply (A 7) (fst send b) 3 3)
      ∙ sym (homPresℤ· to-seven (fst b) (pos 9)) ∙ cong (fst to-seven) (snd b) ∙ pres1 (snd to-seven)

private
  abstract
    image : ImageBound 3 (fst send)
    image l b = source-bound {A = fst Odd} fst odd-bound l (λ i → fst send (b i) , three (b i))

    kernel : ImageBound 3 (λ (x : Ker send) → fst x)
    kernel l f = T.map (λ { (c , h) → c , λ i j p → kerGroup≡ Nine.scale
        (isInjective→isMono E₅ FifthInjection.injective (cong fst (h i j p))) })
      (SixthCyclic.bound l (λ i → fst E₅ (fst (fst (f i))) , snd (f i)))

abstract
  bound : Bound 9 (fst B)
  bound = extension (idGroupHom {G = B}) send image kernel

  nonzero : T.∥ Σ[ b ∈ fst B ] (¬ (fst b ≡ 1π' 15)) × (¬ isInIm E₄ (fst b)) ∥₁
  nonzero = T.map (λ { (x , e) → (eight (fst read x) ,
      sym (multiply (A 5) (fst read x) 9 8) ∙ JamesOddLower.period (fst read x)) ,
      survives x e , separated x e }) lifts

module Generator (x : fst (A 5)) (p : pos 9 ℤ[ A 5 ]· x ≡ 1π' 15)
    (nz : ¬ (pos 3 ℤ[ A 5 ]· x ≡ 1π' 15)) where
  private
    b : fst B
    b = x , p
    module C = Generated B b 8 (kerGroup≡ Nine.scale (homPresℤ· forget b (pos 9) ∙ p))
    hit : ¬ (C.map (3 , tt) ≡ U.1g)
    hit z = nz (sym (homPresℤ· forget b (pos 3)) ∙ cong fst z)
    module Check = CyclicTests.Test.For 8 (3 , tt) (3 , tt) tt C.hom hit hit

  chart : GroupEquiv (ℤGroup/ 9) B
  chart = Check.chart bound

  at-one : fst (fst (fst chart) (1 , tt)) ≡ x
  at-one = cong fst (U.·IdR b)
