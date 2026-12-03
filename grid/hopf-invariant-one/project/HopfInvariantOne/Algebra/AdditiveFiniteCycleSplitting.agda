{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.AdditiveFiniteCycleSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber; isFinSetΠ)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteBooleanCharacterLifting as Lift
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit

coordinate-exponent : {A : AbGroup ℓ-zero} (I : Type₀)
  (chart : AbGroupEquiv A (ΠAbGroup {X = I} (λ _ → Scalars))) → Bit.Line.Two A
coordinate-exponent {A} I chart x = sym (retEq (chart .fst) (H._+_ x x))
  ∙ cong (invEq (chart .fst)) (IsGroupHom.pres· (chart .snd) x x
    ∙ funExt (λ i → cancel (chart .fst .fst x i)) ∙ sym (IsGroupHom.pres1 (chart .snd)))
  ∙ retEq (chart .fst) H.0g
  where
  module H = AbGroupStr (A .snd)
  cancel : (b : Bool) → b ⊕ b ≡ false
  cancel false = refl
  cancel true = refl

module At {A B C : AbGroup ℓ-zero} (incoming : AbGroupHom A B) (outgoing : AbGroupHom B C)
  (twoA : Bit.Line.Two A) (finiteC : isFinSet (C .fst))
  (I : Type₀) (order : isFinOrd I) (read : AbGroupEquiv B (ΠAbGroup {X = I} (λ _ → Scalars))) where
  module H = AbGroupStr (B .snd)
  K : AbGroup ℓ-zero
  K = Group→AbGroup (kerGroup outgoing) (λ x y → kerGroup≡ outgoing (H.+Comm (x .fst) (y .fst)))
  include : AbGroupHom K B
  include = fst , makeIsGroupHom λ _ _ → refl
  Splitting = Lift.At.LinearPreimage incoming twoA K include
  private
    e : F.Fin (order .fst) ≃ I
    e = compEquiv FinData≃SumFin (invEquiv (order .snd))
    character : (j : F.Fin (order .fst)) → AbGroupHom K Scalars
    character j = compGroupHom (compGroupHom include (read .fst .fst , read .snd))
      ((λ f → f (e .fst j)) , makeIsGroupHom λ _ _ → refl)
    inject : (x y : B .fst) → read .fst .fst x ≡ read .fst .fst y → x ≡ y
    inject x y p = sym (retEq (read .fst) x) ∙ cong (invEq (read .fst)) p ∙ retEq (read .fst) y
    separates : (x y : K .fst) → ((j : F.Fin (order .fst)) → character j .fst x ≡ character j .fst y) → x ≡ y
    separates x y h = kerGroup≡ outgoing (inject (x .fst) (y .fst) (funExt λ i →
      subst (λ t → read .fst .fst (x .fst) t ≡ read .fst .fst (y .fst) t) (secEq e i) (h (invEq e i))))
    finiteB : isFinSet (B .fst)
    finiteB = EquivPresIsFinSet (invEquiv (read .fst)) (isFinSetΠ (I , isFinOrd→isFinSet order) (λ _ → Bool , isFinSetBool))
    cancel : (b : Bool) → b ⊕ b ≡ false
    cancel false = refl
    cancel true = refl
    two : Bit.Line.Two K
    two x = kerGroup≡ outgoing (inject ((x .fst) H.+ (x .fst)) H.0g
      (IsGroupHom.pres· (read .snd) (x .fst) (x .fst) ∙ funExt (λ i → cancel (read .fst .fst (x .fst) i))
       ∙ sym (IsGroupHom.pres1 (read .snd))))
  choose : ((z : B .fst) → isInKer outgoing z → isInIm incoming z) → PT.∥ Splitting ∥₁
  choose exact = Lift.At.choose incoming twoA (order .fst) K
    (isFinSetFiber (_ , finiteB) (_ , finiteC) (outgoing .fst) _) two character separates include (λ z → exact (z .fst) (z .snd))
