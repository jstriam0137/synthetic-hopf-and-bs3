{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSquare where

-- The unstable square α₁(3) ∘ α₁(6) is nonzero. Its first
-- suspension lies in the kernel of the second James stage.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (eleven-five)
open import TripleSphereRealization using (Y₄; Y₅; Y₆; Y₈; Y₉; Y₁₀; X₈; X₁₂)
open import ThirdEndpoints using (module Axis)
open import SevenLowPeriods using (nine)
open import ThirdSquareRead using (A; G)
open import RimInjection using (b)
open import BetaOne as B using (α₁)
open import SuspendedClasses using (normalize)
import StemSeven.JamesReading as J
import StemSeven.ThirdWitness as W
import ThirdSquareRead
import LiteralRise

record Good : Type₀ where
  constructor good
  field
    a : S₊∙ 6 →∙ S₊∙ 3
    three : pos 3 ℤ[ G ]· ∣ a ∣₂ ≡ 1π' 6
    raised : fst double ∣ a ∣₂ ≡ ∣ α₁ 0 ∣₂
    nonzero : ¬ (∣ a ∘∙ α₁ 1 ∣₂ ≡ 1π' 9)
    kernel : isInKer (π'∘∙Hom 9 b) (fst (suspMapπ'Hom {A = S₊∙ 3} 8) ∣ a ∘∙ α₁ 1 ∣₂)

private
  open IsGroupHom
  module D = Axis 0
  module R = LiteralRise.From 5 (S₊∙ 3)
  module H = J.M.InDegree 9
  module U = GroupStr (snd (π'Gr 10 (S₊∙ 5)))
  read = π'∘∙Hom 9 J.read-word
  enter = compGroupHom (suspMapπ'Hom {A = S₊∙ 3} 8) (π'∘∙Hom 9 b)
  h : GroupHom A (π'Gr 10 (S₊∙ 5))
  h = compGroupHom (compGroupHom enter read) (Iso.fun (fst H.adj) , snd H.adj)

  abstract
    unmarked : Σ[ n ∈ ℕ ] pos n ℤ[ D.G ]· fst double W.element ≡ ∣ α₁ 0 ∣₂
    unmarked = D.multiple _ _
      ((sym (homPresℤ· double W.element (pos 3)) ∙ cong (fst double) W.period ∙ pres1 (snd double)) ,
        λ e → W.nonzero (injective W.element e)) (B.three 0)

x : fst G
x = pos (fst unmarked) ℤ[ G ]· W.element

abstract
  raised : fst double x ≡ ∣ α₁ 0 ∣₂
  raised = homPresℤ· double W.element (pos (fst unmarked)) ∙ snd unmarked

  period : pos 3 ℤ[ G ]· x ≡ 1π' 6
  period = injective _ (homPresℤ· double x (pos 3)
    ∙ cong (pos 3 ℤ[ D.G ]·_) raised ∙ B.three 0)

  killed : (z : fst A) → isInKer enter z
  killed z = post-injective 9 J.read-word J.M.read-connected (fst enter z)
    (isoFunInjective (fst H.adj) _ _ (zero ∙ sym (pres1 (snd H.adj))))
    where
    zero : fst h z ≡ 1π' 11
    zero = sym (U.·IdR (fst h z))
      ∙ cong (fst h z U.·_) (sym (Chart.period 1 (π'Gr 10 (S₊∙ 5)) eleven-five (fst h z)))
      ∙ sym (homPresℤ· h z (pos 3)) ∙ cong (fst h) (nine z) ∙ pres1 (snd h)

module For (a : S₊∙ 6 →∙ S₊∙ 3) (e : fst double ∣ a ∣₂ ≡ ∣ α₁ 0 ∣₂) where
  private
    g₀ = R.literal 1 a
    g = suspFun∙ (fst g₀)
    module M = ThirdSquareRead.With Y₄ Y₅ Y₆ X₈ Y₈ Y₉ Y₁₀ X₁₂ nine a g₀
    abstract
      step : ∣ g ∣₂ ≡ ∣ α₁ 0 ∣₂
      step = R.compare 2 a ∙ e

      last : ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ α₁ 1 ∣₂
      last = cong ∣_∣₂ (normalize 7 g) ∙ cong (fst (suspMapπ'Hom 7)) step ∙ B.step 0

  abstract
    nonzero : ¬ (∣ a ∘∙ α₁ 1 ∣₂ ≡ 1π' 9)
    nonzero z = M.At.nonzero (sym (R.compare 2 a))
      (cong (pos 3 ℤ[ D.G ]·_) step ∙ B.three 0)
      (λ p → B.nonzero 0 (sym step ∙ p)) (cong (fst (π'∘∙Hom 8 a)) last ∙ z)

    result : Good
    result = good a (injective _ (homPresℤ· double ∣ a ∣₂ (pos 3)
      ∙ cong (pos 3 ℤ[ D.G ]·_) e ∙ B.three 0)) e nonzero (killed ∣ a ∘∙ α₁ 1 ∣₂)

abstract
  exists : T.∥ Good ∥₁
  exists = ST.elim {B = λ y → fst double y ≡ ∣ α₁ 0 ∣₂ → T.∥ Good ∥₁}
    (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
    (λ a e → T.∣ For.result a e ∣₁) x raised
