{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorCodegeneracies where

-- Deleting a slot means applying the actual counit to that slot.
-- Ordered word substitutions retain the unit and coproduct coherences.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorCoassociativity as CA
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorWordSubstitution as WS

deleteWord : {n : ℕ} → F.Fin (suc n) → F.Fin (suc n) → List (F.Fin n)
deleteWord F.zero F.zero = []
deleteWord F.zero (F.suc s) = s ∷ []
deleteWord {suc n} (F.suc j) F.zero = F.zero ∷ []
deleteWord {suc n} (F.suc j) (F.suc s) = WS.mapWord F.suc (deleteWord j s)

delete-self : {n : ℕ} (j : F.Fin (suc n)) → deleteWord j j ≡ []
delete-self F.zero = refl
delete-self {suc n} (F.suc j) = cong (WS.mapWord F.suc) (delete-self j)

imageWord : {S : Type₀} → MC.SlotImage S → List S
imageWord (MC.singleSlot s) = s ∷ []
imageWord (MC.splitSlot l r) = l ∷ r ∷ []

imageWord-map : {S T : Type₀} (f : S → T) (p : MC.SlotImage S)
  → imageWord (MC.mapSlotImage f p) ≡ WS.mapWord f (imageWord p)
imageWord-map f (MC.singleSlot s) = refl
imageWord-map f (MC.splitSlot l r) = refl

faceWord : {n : ℕ} → F.Fin (suc (suc n)) → F.Fin n → List (F.Fin (suc n))
faceWord p s = imageWord (Full.placement p s)

shift-delete : {n : ℕ} (j : F.Fin (suc n)) (w : List (F.Fin (suc n)))
  → WS.substituteWord (deleteWord (F.suc j)) (WS.mapWord F.suc w)
    ≡ WS.mapWord F.suc (WS.substituteWord (deleteWord j) w)
shift-delete j w = WS.substitute-after-map F.suc (deleteWord (F.suc j)) w
  ∙ sym (WS.map-after-substitute F.suc (deleteWord j) w)

shift-face : {n : ℕ} (p : F.Fin (suc (suc n))) (w : List (F.Fin n))
  → WS.substituteWord (faceWord (F.suc p)) (WS.mapWord F.suc w)
    ≡ WS.mapWord F.suc (WS.substituteWord (faceWord p) w)
shift-face p w = WS.substitute-after-map F.suc (faceWord (F.suc p)) w
  ∙ WS.substitute-cong (λ s → faceWord (F.suc p) (F.suc s))
      (λ s → WS.mapWord F.suc (faceWord p s))
      (λ s → imageWord-map F.suc (Full.placement p s)) w
  ∙ sym (WS.map-after-substitute F.suc (faceWord p) w)

delete-first-shift : {n : ℕ} (w : List (F.Fin n))
  → WS.substituteWord (deleteWord F.zero) (WS.mapWord F.suc w) ≡ w
delete-first-shift [] = refl
delete-first-shift (s ∷ w) = cong (s ∷_) (delete-first-shift w)

earlier-word : {n : ℕ} (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
  → F.toℕ i ≤ F.toℕ j → (s : F.Fin (suc n))
  → WS.substituteWord (deleteWord (F.suc j)) (faceWord (F.weakenFin i) s)
    ≡ WS.substituteWord (faceWord i) (deleteWord j s)
earlier-word F.zero j order s = WS.substitute-single (deleteWord (F.suc j)) (F.suc s)
  ∙ sym (WS.substitute-singletons F.suc (deleteWord j s))
earlier-word (F.suc i) F.zero order s = Empty.rec (¬-<-zero order)
earlier-word {suc n} (F.suc F.zero) (F.suc j) order F.zero = refl
earlier-word {suc n} (F.suc (F.suc i)) (F.suc j) order F.zero = refl
earlier-word {suc n} (F.suc i) (F.suc j) order (F.suc s) =
  cong (WS.substituteWord (deleteWord (F.suc (F.suc j))))
    (imageWord-map F.suc (Full.placement (F.weakenFin i) s))
  ∙ shift-delete (F.suc j) (faceWord (F.weakenFin i) s)
  ∙ cong (WS.mapWord F.suc) (earlier-word i j (pred-≤-pred order) s)
  ∙ sym (shift-face i (deleteWord j s))

later-word : {n : ℕ} (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
  → F.toℕ j < F.toℕ i → (s : F.Fin (suc n))
  → WS.substituteWord (deleteWord (F.weakenFin j)) (faceWord (F.suc i) s)
    ≡ WS.substituteWord (faceWord i) (deleteWord j s)
later-word F.zero j order s = Empty.rec (¬-<-zero order)
later-word (F.suc i) F.zero order F.zero = refl
later-word {suc n} (F.suc i) F.zero order (F.suc s) =
  cong (WS.substituteWord (deleteWord F.zero))
    (imageWord-map F.suc (Full.placement (F.suc i) s))
  ∙ delete-first-shift (faceWord (F.suc i) s)
  ∙ sym (WS.substitute-single (faceWord (F.suc i)) s)
later-word {suc n} (F.suc F.zero) (F.suc j) order F.zero =
  Empty.rec (¬-<-zero (pred-≤-pred order))
later-word {suc n} (F.suc (F.suc i)) (F.suc j) order F.zero = refl
later-word {suc n} (F.suc i) (F.suc j) order (F.suc s) =
  cong (WS.substituteWord (deleteWord (F.suc (F.weakenFin j))))
    (imageWord-map F.suc (Full.placement (F.suc i) s))
  ∙ shift-delete (F.weakenFin j) (faceWord (F.suc i) s)
  ∙ cong (WS.mapWord F.suc) (later-word i j (pred-≤-pred order) s)
  ∙ sym (shift-face i (deleteWord j s))

left-word-identity : {n : ℕ} (j : F.Fin (suc n)) (s : F.Fin n)
  → WS.substituteWord (deleteWord j) (faceWord (F.weakenFin j) s) ≡ s ∷ []
left-word-identity F.zero s = refl
left-word-identity {suc n} (F.suc F.zero) F.zero = refl
left-word-identity {suc n} (F.suc (F.suc j)) F.zero = refl
left-word-identity {suc n} (F.suc j) (F.suc s) =
  cong (WS.substituteWord (deleteWord (F.suc j)))
    (imageWord-map F.suc (Full.placement (F.weakenFin j) s))
  ∙ shift-delete j (faceWord (F.weakenFin j) s)
  ∙ cong (WS.mapWord F.suc) (left-word-identity j s)

right-word-identity : {n : ℕ} (j : F.Fin (suc n)) (s : F.Fin n)
  → WS.substituteWord (deleteWord j) (faceWord (F.suc j) s) ≡ s ∷ []
right-word-identity {suc n} F.zero F.zero = refl
right-word-identity {suc n} F.zero (F.suc s) = refl
right-word-identity {suc n} (F.suc j) F.zero = refl
right-word-identity {suc n} (F.suc j) (F.suc s) =
  cong (WS.substituteWord (deleteWord (F.suc j)))
    (imageWord-map F.suc (Full.placement (F.suc j) s))
  ∙ shift-delete j (faceWord (F.suc j) s)
  ∙ cong (WS.mapWord F.suc) (right-word-identity j s)

codegeneracy : (n : ℕ) → F.Fin (suc n) → CommRingHom (Full.C (suc n)) (Full.C n)
codegeneracy n j = WS.Substitution.hom (deleteWord j)

private
  image-word-value : (S : Type₀) (p : MC.SlotImage S) (n : ℕ)
    → MC.SlotInterpretation.interpretImage S p n ≡ WS.InSlots.wordValue S (imageWord p) n
  image-word-value S (MC.singleSlot s) n = sym (WS.InSlots.single-value S s n)
  image-word-value S (MC.splitSlot l r) n = CA.InSlots.delta-convolution S l r n
    ∙ WS.InSlots.Cong.convolution-cong S
        (M.Slots.ξ S l) (M.Slots.ξ S r)
        (M.Slots.ξ S l) (WS.InSlots.wordValue S (r ∷ []))
        (λ _ → refl) (λ k → sym (WS.InSlots.single-value S r k)) n

face-is-word : (n : ℕ) (p : F.Fin (suc (suc n))) (x : Full.C n .fst)
  → Full.face n p .fst x ≡ WS.Substitution.hom (faceWord p) .fst x
face-is-word n p = CP.hom-agreement (Full.face n p) (WS.Substitution.hom (faceWord p))
  (λ _ → refl)
  (λ { (s , k) → Full.Coface.ξ-image p s (suc k)
    ∙ image-word-value (F.Fin (suc n)) (Full.placement p s) (suc k) })

left-identity : (n : ℕ) (j : F.Fin (suc n)) (x : Full.C n .fst)
  → codegeneracy n j .fst (Full.face n (F.weakenFin j) .fst x) ≡ x
left-identity n j x = cong (codegeneracy n j .fst) (face-is-word n (F.weakenFin j) x)
  ∙ WS.Composition.composition (faceWord (F.weakenFin j)) (deleteWord j) x
  ∙ WS.word-substitution-cong
      (λ s → WS.substituteWord (deleteWord j) (faceWord (F.weakenFin j) s))
      (λ s → s ∷ []) (left-word-identity j) x
  ∙ WS.identity (F.Fin n) x

right-identity : (n : ℕ) (j : F.Fin (suc n)) (x : Full.C n .fst)
  → codegeneracy n j .fst (Full.face n (F.suc j) .fst x) ≡ x
right-identity n j x = cong (codegeneracy n j .fst) (face-is-word n (F.suc j) x)
  ∙ WS.Composition.composition (faceWord (F.suc j)) (deleteWord j) x
  ∙ WS.word-substitution-cong
      (λ s → WS.substituteWord (deleteWord j) (faceWord (F.suc j) s))
      (λ s → s ∷ []) (right-word-identity j) x
  ∙ WS.identity (F.Fin n) x

earlier : (n : ℕ) (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
  → F.toℕ i ≤ F.toℕ j → (x : Full.C (suc n) .fst)
  → codegeneracy (suc n) (F.suc j) .fst (Full.face (suc n) (F.weakenFin i) .fst x)
    ≡ Full.face n i .fst (codegeneracy n j .fst x)
earlier n i j order x =
  cong (codegeneracy (suc n) (F.suc j) .fst) (face-is-word (suc n) (F.weakenFin i) x)
  ∙ WS.Composition.composition (faceWord (F.weakenFin i)) (deleteWord (F.suc j)) x
  ∙ WS.word-substitution-cong
      (λ s → WS.substituteWord (deleteWord (F.suc j)) (faceWord (F.weakenFin i) s))
      (λ s → WS.substituteWord (faceWord i) (deleteWord j s)) (earlier-word i j order) x
  ∙ sym (WS.Composition.composition (deleteWord j) (faceWord i) x)
  ∙ sym (face-is-word n i (codegeneracy n j .fst x))

later : (n : ℕ) (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
  → F.toℕ j < F.toℕ i → (x : Full.C (suc n) .fst)
  → codegeneracy (suc n) (F.weakenFin j) .fst (Full.face (suc n) (F.suc i) .fst x)
    ≡ Full.face n i .fst (codegeneracy n j .fst x)
later n i j order x =
  cong (codegeneracy (suc n) (F.weakenFin j) .fst) (face-is-word (suc n) (F.suc i) x)
  ∙ WS.Composition.composition (faceWord (F.suc i)) (deleteWord (F.weakenFin j)) x
  ∙ WS.word-substitution-cong
      (λ s → WS.substituteWord (deleteWord (F.weakenFin j)) (faceWord (F.suc i) s))
      (λ s → WS.substituteWord (faceWord i) (deleteWord j s)) (later-word i j order) x
  ∙ sym (WS.Composition.composition (deleteWord j) (faceWord i) x)
  ∙ sym (face-is-word n i (codegeneracy n j .fst x))
