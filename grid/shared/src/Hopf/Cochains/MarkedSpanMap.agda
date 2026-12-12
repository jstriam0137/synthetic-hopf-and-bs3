{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Cochains.MarkedSpanMap where

-- A map of marked suspension cones with ordinary commuting paths.
-- The complete matching path is retained, including both edge corrections.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.GroupoidLaws using (assoc; symDistr; cong-∙)
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
import Hopf.Cochains.MarkedSuspension as Marked

private
  variable
    ℓ ℓZ ℓP : Level

abstract
  markedBoundaryDistribution : {A : Type ℓ} {a b c d e f g h : A}
    (cn : a ≡ b) (ln : b ≡ c) (m : a ≡ d)
    (cs : d ≡ e) (ls : e ≡ f) (q : e ≡ g) (r : g ≡ h) →
    (sym ln ∙ ((sym cn ∙ m) ∙ (cs ∙ q))) ∙ r ≡
    (sym (cn ∙ ln) ∙ m) ∙ ((cs ∙ ls) ∙ ((sym ls ∙ q) ∙ r))
  markedBoundaryDistribution cn ln m cs ls q r = sym
    (cong₂ _∙_ (cong (_∙ m) (symDistr cn ln))
       (assoc (cs ∙ ls) (sym ls ∙ q) r
        ∙ cong (_∙ r)
          (sym (assoc cs ls (sym ls ∙ q)) ∙ cong (cs ∙_) (compPathl-cancel ls q)))
     ∙ cong (_∙ ((cs ∙ q) ∙ r)) (sym (assoc (sym ln) (sym cn) m))
     ∙ assoc (sym ln ∙ (sym cn ∙ m)) (cs ∙ q) r
     ∙ cong (_∙ r) (sym (assoc (sym ln) (sym cn ∙ m) (cs ∙ q))))

module Construction {ℓ : Level}
  (L R B L' R' B' : Type ℓ)
  (lb : L → B) (rb : R → B) (lb' : L' → B') (rb' : R' → B')
  (mapL : L → L') (mapR : R → R') (mapB : B → B')
  (left : (l : L) → mapB (lb l) ≡ lb' (mapL l))
  (right : (r : R) → mapB (rb r) ≡ rb' (mapR r)) where

  module Source = Marked.Marked lb rb
  module Target = Marked.Marked lb' rb'

  mapCone : Pullback lb rb → Pullback lb' rb'
  mapCone cone = mapL (fst cone) , mapR (fst (snd cone)) ,
    (sym (left (fst cone)) ∙ cong mapB (snd (snd cone))) ∙ right (fst (snd cone))

  imageMarks : {Z : Type ℓZ} {P : Type ℓP} → Source.Marks Z P → Target.Marks Z P
  Target.reference (imageMarks marks) p = mapCone (Source.reference marks p)
  Target.equator (imageMarks marks) = mapB ∘ Source.equator marks
  Target.constant (imageMarks marks) p = cong mapB (Source.constant marks p)
    ∙ left (fst (Source.reference marks p))

  abstract
    imageReads : {Z : Type ℓZ} {P : Type ℓP}
      (marks : Source.Marks Z P) (g : Susp Z → P) →
      mapCone (Source.readMarks marks g) ≡ Target.readMarks (imageMarks marks) g
    imageReads marks g i = mapL (fst (Source.reference marks (g north))) ,
      mapR (fst (snd (Source.reference marks (g south)))) , matching i
      where
      cn : Source.equator marks (λ _ → g north) ≡ lb (fst (Source.reference marks (g north)))
      cn = Source.constant marks (g north)
      cs : Source.equator marks (λ _ → g south) ≡ lb (fst (Source.reference marks (g south)))
      cs = Source.constant marks (g south)
      ln : mapB (lb (fst (Source.reference marks (g north))))
        ≡ lb' (mapL (fst (Source.reference marks (g north))))
      ln = left (fst (Source.reference marks (g north)))
      ls : mapB (lb (fst (Source.reference marks (g south))))
        ≡ lb' (mapL (fst (Source.reference marks (g south))))
      ls = left (fst (Source.reference marks (g south)))
      q : lb (fst (Source.reference marks (g south)))
        ≡ rb (fst (snd (Source.reference marks (g south))))
      q = snd (snd (Source.reference marks (g south)))
      r : mapB (rb (fst (snd (Source.reference marks (g south)))))
        ≡ rb' (mapR (fst (snd (Source.reference marks (g south)))))
      r = right (fst (snd (Source.reference marks (g south))))
      m : Source.equator marks (λ _ → g north) ≡ Source.equator marks (λ _ → g south)
      m = cong (Source.equator marks) (Source.meridianFunction g)

      distribution : cong mapB ((sym cn ∙ m) ∙ (cs ∙ q)) ≡
        (sym (cong mapB cn) ∙ cong mapB m) ∙ (cong mapB cs ∙ cong mapB q)
      distribution = cong-∙ mapB (sym cn ∙ m) (cs ∙ q)
        ∙ cong₂ _∙_ (cong-∙ mapB (sym cn) m) (cong-∙ mapB cs q)

      matching : (sym ln ∙ cong mapB ((sym cn ∙ m) ∙ (cs ∙ q))) ∙ r ≡
        (sym (cong mapB cn ∙ ln) ∙ cong mapB m) ∙
          ((cong mapB cs ∙ ls) ∙ ((sym ls ∙ cong mapB q) ∙ r))
      matching = cong (λ p → (sym ln ∙ p) ∙ r) distribution
        ∙ markedBoundaryDistribution (cong mapB cn) ln (cong mapB m)
            (cong mapB cs) ls (cong mapB q) r
