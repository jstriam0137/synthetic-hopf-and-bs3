{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NegativeFourthMultiple where

-- Put the scalar on the right so that a contraction of four
-- times the original composite gives a selected right track.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π; -Π; ∙Π∘∙; 1Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.EtaPre as P
open ST using (∣_∣₂)
open IsGroupHom

four : {n : ℕ} {Y : Pointed₀} → (S₊∙ (suc n) →∙ Y) → S₊∙ (suc n) →∙ Y
four u = ∙Π (∙Π u u) (∙Π u u)

private
  abstract
    scalar : {n : ℕ} {Y : Pointed₀} (u : S₊∙ (suc n) →∙ Y) →
      ∣ four u ∣₂ ≡ pos 4 ℤ[ π'Gr n Y ]· ∣ u ∣₂
    scalar {n} {Y} u = cong₂ A._·_ pair pair ∙ cong (pos 2 ℤ[ π'Gr n Y ]· ∣ u ∣₂ A.·_) (sym (A.·IdR _))
      ∙ sym (multiply (π'Gr n Y) ∣ u ∣₂ 2 2)
      where
      module A = GroupStr (snd (π'Gr n Y))
      pair : ∣ u ∣₂ A.· ∣ u ∣₂ ≡ pos 2 ℤ[ π'Gr n Y ]· ∣ u ∣₂
      pair = cong (∣ u ∣₂ A.·_) (sym (A.·IdR ∣ u ∣₂))

    negative : {n : ℕ} {A B : Pointed₀} (f : A →∙ B) (u : S₊∙ (suc (suc n)) →∙ A) →
      f ∘∙ -Π u ≡ -Π (f ∘∙ u)
    negative f u = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

    null-neg : {n : ℕ} {Y : Pointed₀} → -Π (1Π {A = Y} {n = suc (suc n)}) ≡ 1Π
    null-neg = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

module At {n m : ℕ} (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) (k : ℕ) where
  h = suspMap m u
  last = -Π (four h ∘∙ degree (suc m) k)
  B = π'Gr (suc m) (S₊∙ (suc (suc n)))
  module A = GroupStr (snd B)

  abstract
    marked : ∣ last ∣₂ ≡ A.inv (pos (k · 4) ℤ[ B ]· ∣ h ∣₂)
    marked = cong A.inv (source-degree (suc m) k (four h)
      ∙ cong (pos k ℤ[ B ]·_) (scalar h) ∙ sym (multiply B ∣ h ∣₂ k 4))

    move : ∣ last ∣₂ ≡ ∣ (-Π (degree (suc n) (k · 4))) ∘∙ h ∣₂
    move = marked ∙ cong A.inv (sym (target-degree u (k · 4)))
      ∙ sym (presinv (snd (P.With.At.by u (S₊∙ (suc (suc n))))) ∣ degree (suc n) (k · 4) ∣₂)

    null : {Y : Pointed₀} (g : S₊∙ (suc (suc n)) →∙ Y) →
      four (g ∘∙ h) ≡ 1Π → g ∘∙ last ≡ 1Π
    null g p = negative g _ ∙ cong -Π (sym (∘∙-assoc g (four h) (degree (suc m) k))
      ∙ cong (_∘∙ degree (suc m) k) (∙Π∘∙ (suc m) (∙Π h h) (∙Π h h) g
        ∙ cong₂ ∙Π (∙Π∘∙ (suc m) h h g) (∙Π∘∙ (suc m) h h g) ∙ p)
      ∙ constantPointed≡ _ refl) ∙ null-neg

    before : (Y : Pointed₀) (x : fst (π'Gr (suc (suc n)) Y)) →
      fst (P.With.At.by last Y) x ≡ GroupStr.inv (snd (π'Gr (suc (suc m)) Y))
        (pos (k · 4) ℤ[ π'Gr (suc (suc m)) Y ]· fst (P.With.At.by h Y) x)
    before Y = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let f = π'∘∙Hom (suc (suc m)) g
          E = suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc m)
          z = pos (k · 4) ℤ[ B ]· ∣ h ∣₂
      in cong (fst f) (cong (fst E) marked ∙ presinv (snd E) z)
        ∙ presinv (snd f) (fst E z)
        ∙ cong (GroupStr.inv (snd (π'Gr (suc (suc m)) Y)))
          (cong (fst f) (homPresℤ· E ∣ h ∣₂ (pos (k · 4)))
          ∙ homPresℤ· f ∣ suspMap (suc m) h ∣₂ (pos (k · 4)))
