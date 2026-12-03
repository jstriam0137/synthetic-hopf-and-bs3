{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveFrobeniusSupport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; ·-suc; discreteℕ; 0≡m·0) renaming (_·_ to _·ℕ_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; <-asym; ¬-<-zero; ≤SumLeft)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; isSetBool)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Vec as V
import Cubical.Data.Vec.OperationsNat as Vec
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.CubicFrobenius as Frob
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Path
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Mask

module Power (j : ℕ) where
  t = Frob.twoPower j
  data Small : ∀ {p} → Vars.Grade p → Type₀ where
    head : ∀ {p a} {w : Vars.Grade p} → 0 < a → a < t → Small (a V.∷ w)
    tail : ∀ {p a} {w : Vars.Grade p} → Small w → Small (a V.∷ w)
  private
    no-multiple : ∀ a b → 0 < a → a < t → ¬ (t ·ℕ b ≡ a)
    no-multiple a zero pos small eq = ¬-<-zero (subst (0 <_) (sym (0≡m·0 t ∙ eq)) pos)
    no-multiple a (suc b) pos small eq = <-asym small (subst (t ≤_) (sym (·-suc t b) ∙ eq) ≤SumLeft)
    zero-gate : ∀ a b → Mask.gate a b false ≡ false
    zero-gate a b with discreteℕ a b
    ... | yes _ = refl
    ... | no _ = refl
    cons-times : ∀ {p} k a (ds : Vars.Grade p) → Vars.times k (a V.∷ ds) ≡ (k ·ℕ a) V.∷ Vars.times k ds
    cons-times zero a ds = refl
    cons-times (suc k) a ds = cong ((a V.∷ ds) Vec.+n-vec_) (cons-times k a ds)
    missed : ∀ {p} (v ds : Vars.Grade p) → Small v → Path.Boolean.charges v (Vars.times t ds) ≡ false
    missed (a V.∷ w) (b V.∷ ds) (head pos small) = cong (Path.Boolean.charges (a V.∷ w)) (cons-times t b ds)
      ∙ Mask.off (t ·ℕ b) a _ (no-multiple a b pos small)
    missed (a V.∷ w) (b V.∷ ds) (tail bad) = cong (Path.Boolean.charges (a V.∷ w)) (cons-times t b ds)
      ∙ cong (Mask.gate (t ·ℕ b) a) (missed w ds bad) ∙ zero-gate (t ·ℕ b) a

  module At (p : ℕ) where
    module R = CommRingStr (Vars.R p .snd)
    module C = Frob.CharacteristicTwo (Vars.R p) (Vars.two-zero p)
    module E = Exponentiation (Vars.R p)
    private
      monomial-power : ∀ x k → Vars.monomial x E.^ k ≡ Vars.monomial (Vars.times k x)
      monomial-power x zero = refl
      monomial-power x (suc k) = cong (Vars.monomial x R.·_) (monomial-power x k)
      bit : ∀ v ds → Vars.At.coeff p v .fst (Vars.monomial ds) ≡ Path.Boolean.charges v ds
      bit v ds with Path.Boolean.charges v ds
      ... | true = refl
      ... | false = refl
    -- Every polynomial is allowed, including sums with cancellation.
    vanishes : (v : Vars.Grade p) → Small v → ∀ y → Vars.At.coeff p v .fst (C.frobenius j y) ≡ false
    vanishes v small = DS.DS-Ind-Prop.f (Vars.Grade p) (λ _ → Bool) (λ _ → Scalars .snd) _ (λ _ → isSetBool _ _) at-zero axis
      (λ {x} {y} hx hy → cong read (C.frobenius-additive j x y) ∙ IsGroupHom.pres· (Vars.At.coeff p v .snd) _ _ ∙ cong₂ _⊕_ hx hy)
      where
      read = Vars.At.coeff p v .fst
      at-zero = cong read (IsCommRingHom.pres0 (C.frobeniusHom j .snd)) ∙ IsGroupHom.pres1 (Vars.At.coeff p v .snd)
      axis : ∀ ds b → read (C.frobenius j (DS.base ds b)) ≡ false
      axis ds false = cong (λ z → read (C.frobenius j z)) (DS.base-neutral ds) ∙ at-zero
      axis ds true = cong read (C.frobenius-is-power j (Vars.monomial ds) ∙ monomial-power ds t) ∙ bit v (Vars.times t ds) ∙ missed v ds small
