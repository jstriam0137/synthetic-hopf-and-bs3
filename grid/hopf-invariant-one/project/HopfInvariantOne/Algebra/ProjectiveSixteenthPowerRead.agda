{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveSixteenthPowerRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; ·-suc; discreteℕ) renaming (_·_ to _·ℕ_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; <-asym; ¬-<-zero; ≤SumLeft)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Vec as V
import Cubical.Data.Vec.OperationsNat
import Cubical.Data.List as L
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.CubicFrobenius as Frob
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as Poly
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Path
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Mask

data Small : ∀ {p} → Vars.Grade p → Type₀ where
  head : ∀ {p a} {w : Vars.Grade p} → 0 < a → a < 16 → Small (a V.∷ w)
  tail : ∀ {p a} {w : Vars.Grade p} → Small w → Small (a V.∷ w)

private
  no-multiple : ∀ a b → 0 < a → a < 16 → ¬ (16 ·ℕ b ≡ a)
  no-multiple a zero pos small eq = ¬-<-zero (subst (0 <_) (sym eq) pos)
  no-multiple a (suc b) pos small eq = <-asym small (subst (16 ≤_) (sym (·-suc 16 b) ∙ eq) ≤SumLeft)
  zero-gate : ∀ u v → Mask.gate u v false ≡ false
  zero-gate u v with discreteℕ u v
  ... | yes _ = refl
  ... | no _ = refl
  cons-times : ∀ {p} k a (ds : Vars.Grade p) → Vars.times k (a V.∷ ds) ≡ (k ·ℕ a) V.∷ Vars.times k ds
  cons-times zero a ds = refl
  cons-times (suc k) a ds = cong ((a V.∷ ds) Cubical.Data.Vec.OperationsNat.+n-vec_) (cons-times k a ds)
  missed : ∀ {p} (v ds : Vars.Grade p) → Small v → Path.Boolean.charges v (Vars.times 16 ds) ≡ false
  missed (a V.∷ w) (b V.∷ ds) (head pos small) = cong (Path.Boolean.charges (a V.∷ w)) (cons-times 16 b ds)
    ∙ Mask.off (16 ·ℕ b) a _ (no-multiple a b pos small)
  missed (a V.∷ w) (b V.∷ ds) (tail bad) = cong (Path.Boolean.charges (a V.∷ w)) (cons-times 16 b ds)
    ∙ cong (Mask.gate (16 ·ℕ b) a) (missed w ds bad) ∙ zero-gate (16 ·ℕ b) a

module At (p : ℕ) where
  module R = CommRingStr (Vars.R p .snd)
  module C = Frob.CharacteristicTwo (Vars.R p) (Vars.two-zero p)
  module P = Poly.At (Vars.R p) (Vars.two-zero p) (Vars.Grade p) Vars.monomial using (module W; step)
  module E = Exponentiation (Vars.R p)
  private
    monomial-power : ∀ x k → Vars.monomial x E.^ k ≡ Vars.monomial (Vars.times k x)
    monomial-power x zero = refl
    monomial-power x (suc k) = cong (Vars.monomial x R.·_) (monomial-power x k)
    bit : ∀ v ds → Vars.At.coeff p v .fst (Vars.monomial ds) ≡ Path.Boolean.charges v ds
    bit v ds with Path.Boolean.charges v ds
    ... | true = refl
    ... | false = refl
    axis : ∀ v (bad : Small v) ds → Vars.At.coeff p v .fst (C.frobenius 4 (Vars.monomial ds)) ≡ false
    axis v bad ds = cong (Vars.At.coeff p v .fst) (C.frobenius-is-power 4 (Vars.monomial ds) ∙ monomial-power ds 16)
      ∙ bit v (Vars.times 16 ds) ∙ missed v ds bad
    linear : ∀ h w → P.W.wordValue (h L.∷ w) 1 ≡ Vars.monomial h R.+ P.W.wordValue w 1
    linear h w = P.step h w 1 ∙ cong (R._+ P.W.wordValue w 1) (cong (Vars.monomial h R.·_) (P.W.word-zero w) ∙ R.·IdR _)
  vanishes : ∀ v → Small v → ∀ w → Vars.At.coeff p v .fst (C.frobenius 4 (P.W.wordValue w 1)) ≡ false
  vanishes v bad L.[] = cong (Vars.At.coeff p v .fst) (IsCommRingHom.pres0 (C.frobeniusHom 4 .snd)) ∙ IsGroupHom.pres1 (Vars.At.coeff p v .snd)
  vanishes v bad (h L.∷ w) = cong (Vars.At.coeff p v .fst) (cong (C.frobenius 4) (linear h w)
    ∙ C.frobenius-additive 4 (Vars.monomial h) (P.W.wordValue w 1))
    ∙ IsGroupHom.pres· (Vars.At.coeff p v .snd) _ _
    ∙ cong₂ Cubical.Data.Bool._⊕_ (axis v bad h) (vanishes v bad w)
