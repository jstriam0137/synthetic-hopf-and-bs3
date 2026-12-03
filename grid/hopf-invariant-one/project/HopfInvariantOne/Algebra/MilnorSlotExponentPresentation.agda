{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorSlotExponentPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-zero; +-suc; ·-comm; znots; snotz; injSuc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.FreeComMonoids.Base as FC
import HopfInvariantOne.Algebra.MonomialMultiplicity as Multiplicity
import HopfInvariantOne.Algebra.MayTensorWeight as May
import HopfInvariantOne.Algebra.MayMonomialReconstruction as Reconstruction
import HopfInvariantOne.Algebra.MilnorInternalGrading as Grading
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity as Lookup
import HopfInvariantOne.Algebra.TrimmedMilnorDigits as Digits

module At (n : ℕ) where
  module W = May.Construction n
  module M = W.M
  module P = Reconstruction.Construction n
  module G = Grading.At n
  module Equality = Multiplicity.Construction W.Variable W.variable-discrete
  DigitsBySlot = F.Fin n → Digits.Digits
  make : (ℕ → W.Variable) → List ℕ → M.Monomial
  make v [] = FC.ε
  make v (r ∷ rs) = M.power FC.⟦ v 0 ⟧ r FC.· make (λ j → v (suc j)) rs
  private
    off : (v : ℕ → W.Variable) (xs : List ℕ) (a : W.Variable) → ((j : ℕ) → ¬ (a ≡ v j)) → M.multiplicity a (make v xs) ≡ 0
    off v [] a different = refl
    off v (r ∷ rs) a different = cong₂ _+_ (M.generator-power-other a (v 0) (different 0) r)
      (off (λ j → v (suc j)) rs a (λ j → different (suc j)))
    on : (v : ℕ → W.Variable) (inject : ∀ i j → v i ≡ v j → i ≡ j)
      (xs : List ℕ) (j : ℕ) → M.multiplicity (v j) (make v xs) ≡ Lookup.digit j xs
    on v inject [] j = refl
    on v inject (r ∷ rs) zero = cong₂ _+_ (M.generator-power-self (v 0) r)
      (off (λ j → v (suc j)) rs (v 0) (λ j e → znots (inject 0 (suc j) e))) ∙ +-zero r
    on v inject (r ∷ rs) (suc j) = cong₂ _+_ (M.generator-power-other (v (suc j)) (v 0) (λ e → snotz (inject (suc j) 0 e)) r)
      (on (λ j → v (suc j)) (λ i j e → injSuc (inject (suc i) (suc j) e)) rs j)

  encode : DigitsBySlot → M.Monomial
  encode rows = P.productFin n (λ s → make (λ j → s , j) (rows s .fst))
  decode : M.Monomial → DigitsBySlot
  decode m s = Digits.tabulate (W.supportBound m) (λ j → M.multiplicity (s , j) m)
  reads : ∀ m s j → Digits.at (decode m s) j ≡ M.multiplicity (s , j) m
  reads m s = Digits.reads (W.supportBound m) _ (λ j → W.outside-support m (s , j))
  counts : ∀ rows s j → M.multiplicity (s , j) (encode rows) ≡ Digits.at (rows s) j
  counts rows s j = P.multiplicity-productFin (s , j) n _
    ∙ May.sumFin-single n s (Digits.at (rows s) j) _
       (on (λ j → s , j) (λ _ _ → cong snd) (rows s .fst) j)
       (λ t different → off (λ j → t , j) (rows t .fst) (s , j) (λ _ e → different (sym (cong fst e))))

  presentation : Iso DigitsBySlot M.Monomial
  Iso.fun presentation = encode
  Iso.inv presentation = decode
  Iso.ret presentation rows = funExt λ s → Digits.ext _ _ λ j → reads (encode rows) s j ∙ counts rows s j
  Iso.sec presentation m = Equality.multiplicity-extensional _ _ λ { (s , j) → counts (decode m) s j ∙ reads m s j }

  private
    power-degree : ∀ a r → G.G.degree (M.power FC.⟦ a ⟧ r) ≡ r · G.cost a
    power-degree a zero = refl
    power-degree a (suc r) = cong (G.cost a +_) (power-degree a r)
    degree-row : (s : F.Fin n) (k : ℕ) (xs : List ℕ) → G.G.degree (make (λ j → s , j + k) xs) ≡ Exp.degree k xs
    degree-row s k [] = refl
    degree-row s k (r ∷ rs) = cong₂ _+_ (power-degree (s , k) r ∙ ·-comm r (G.cost (s , k)))
      (cong (λ v → G.G.degree (make v rs)) (funExt λ j → cong (s ,_) (sym (+-suc j k))) ∙ degree-row s (suc k) rs)
    degree-product : (q : ℕ) (v : F.Fin q → M.Monomial) → G.G.degree (P.productFin q v) ≡ May.sumFin q (λ j → G.G.degree (v j))
    degree-product zero v = refl
    degree-product (suc q) v = cong (G.G.degree (v F.zero) +_) (degree-product q (λ j → v (F.suc j)))
  internal-degree : ∀ rows → G.G.degree (encode rows) ≡ May.sumFin n (λ s → Exp.degree 0 (rows s .fst))
  internal-degree rows = degree-product n _ ∙ May.sumFin-cong n _ _ λ s →
    cong (λ v → G.G.degree (make v (rows s .fst))) (funExt λ j → cong (s ,_) (sym (+-zero j))) ∙ degree-row s 0 (rows s .fst)
