{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthComposition where

-- There is a single nontrivial map S⁹ → S⁵ up to pointed
-- homotopy. Test the composite on its representative ν₅ η₈.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.FourthStem using (q)
open import LowProducts using (η; ν)
open import UnstableClient using (nine-five; first-at-one)
open import HopfLiftDesuspension using (suspend-composite-at)
open IsGroupHom
open S using (∣_∣₂)

abstract
  suspended : fst (fst nine-five) (1 , tt) ≡ ∣ suspMap 7 (q ∘∙ η 4) ∣₂
  suspended = cong (fst (suspMapπ'Hom {A = S₊∙ 4} 7))
    (cong (fst (π'∘∙Hom 7 q)) (first-at-one 4))

  generator : fst (fst nine-five) (1 , tt) ≡ ∣ ν 0 ∘∙ η 5 ∣₂
  generator = suspended ∙ cong ∣_∣₂ (suspend-composite-at 6 7 q (η 4))

module At (m : ℕ) where
  private
    zero : (y : π' (suc m) (S₊∙ 9)) → isInKer (π'∘∙Hom m (const∙ (S₊∙ 9) (S₊∙ 5))) y
    zero = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (constantPointed≡ _ refl)
    assoc : (y : π' (suc m) (S₊∙ 9)) → fst (π'∘∙Hom m (ν 0 ∘∙ η 5)) y ≡
      fst (π'∘∙Hom m (ν 0)) (fst (π'∘∙Hom m (η 5)) y)
    assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc (ν 0) (η 5) g)

  abstract
    kills : (x : π' (suc m) (S₊∙ 9)) →
      isInKer (π'∘∙Hom m (ν 0)) (fst (π'∘∙Hom m (η 5)) x) →
      (v : S₊∙ 9 →∙ S₊∙ 5) → isInKer (π'∘∙Hom m v) x
    kills x p v = ℤ/2-elim
      {A = λ i → fst (fst nine-five) i ≡ ∣ v ∣₂ → isInKer (π'∘∙Hom m v) x}
      (λ t → cong act (sym t ∙ pres1 (snd nine-five)) ∙ zero x)
      (λ t → cong act (sym t ∙ generator) ∙ assoc x ∙ p)
      (invEq (fst nine-five) ∣ v ∣₂) (secEq (fst nine-five) ∣ v ∣₂)
      where
      act : π' 9 (S₊∙ 5) → π' (suc m) (S₊∙ 5)
      act = S.rec S.squash₂ (λ f → fst (π'∘∙Hom m f) x)

module In (m : ℕ) (trivial : isContr (π' (suc m) (S₊∙ 8))) where
  a = suspMap 6 q
  w = suspMap 7 (q ∘∙ η 4)
  post = π'∘∙Hom m a
  mark = suspended
  abstract
    kill : (g : S₊∙ (suc m) →∙ S₊∙ 9) (x : π' 9 (S₊∙ 5)) → S.map (_∘∙ g) x ≡ 1π' (suc m)
    kill g = S.elim (λ _ → S.isSetPathImplicit) (At.kills m ∣ g ∣₂
      (cong (fst post) (isContr→isProp trivial ∣ η 5 ∘∙ g ∣₂ (1π' (suc m))) ∙ pres1 (snd post)))

    vanish : (g : S₊∙ (suc m) →∙ S₊∙ 9) → ∣ w ∘∙ g ∣₂ ≡ 1π' (suc m)
    vanish g = kill g ∣ w ∣₂
