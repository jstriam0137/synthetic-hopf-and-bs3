{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenSixImage where

-- An explicit normal form for a triple on the thirteenth diagonal
-- at S⁶. The binary class admits the representative ν₆σ₉ν₁₆.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙; up∙-composition; up)
open import LowProducts using (ν; η)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupEquiv→GroupHom)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SixthReflection using (A; E₆)
open import ThirteenLowerCharts using (P)
open import ThirteenBottomComplete using (nineteen-six; module Five; module Six)
open import ThirteenDeltaLift using (d₆; seven)
import ThirteenBinary
import TenthJoinParity
import SixthKernelEpsilon

word : S₊∙ 19 →∙ S₊∙ 6
word = ν 1 ∘∙ (σ 0 ∘∙ ν 11)

private
  e = fst nineteen-six
  h = GroupEquiv→GroupHom nineteen-six
  mul : fst A → fst A
  mul x = pos 3 ℤ[ A ]· x
  short : fst P
  short = fzero , fone

  abstract
    value : fst e short ≡ ∣ word ∣₂
    value = Six.binary ∙ isInjective→isMono E₆ (SixthKernelEpsilon.injective Five.zero)
      {d₆} {∣ word ∣₂} (seven ∙ sym TenthJoinParity.product ∙ ThirteenBinary.literal
        ∙ cong ∣_∣₂ (sym (suspend-composite-at 8 18 (ν 1) (σ 0 ∘∙ ν 11)
          ∙ cong (ν 2 ∘∙_) (suspend-composite-at 15 18 (σ 0) (ν 11)))))

    first : (i : Fin 3) → pos 3 ℤ[ P ]· (i , fzero) ≡ (fzero , fzero)
    first (0 , _) = refl
    first (1 , _) = refl
    first (2 , _) = refl
    first (3 , ())

    last : (i : Fin 3) → pos 3 ℤ[ P ]· (i , fone) ≡ short
    last (0 , _) = refl
    last (1 , _) = refl
    last (2 , _) = refl
    last (3 , ())

Form : fst A → Type₀
Form y = (y ≡ 1π' 19) ⊎ (y ≡ ∣ word ∣₂)

abstract
  triple : (x : fst A) → Form (mul x)
  triple x = subst Form (homPresℤ· h (invEq e x) (pos 3)
    ∙ cong mul (secEq e x)) (go (invEq e x))
    where
    go : (v : fst P) → Form (fst e (pos 3 ℤ[ P ]· v))
    go (i , 0 , _) = Sum.inl (cong (fst e) (first i) ∙ pres1 (snd h))
    go (i , 1 , _) = Sum.inr (cong (fst e) (last i) ∙ value)
    go (_ , 2 , ())
