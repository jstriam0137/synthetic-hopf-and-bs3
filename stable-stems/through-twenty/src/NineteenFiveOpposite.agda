{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFiveOpposite where

-- A reversed symbol of type ⟨stem 3, 8, stem 15⟩ can be formed
-- on S⁵ as soon as its last entry has an order-preserving
-- desuspension through S⁷. The 41 suspensions reverse the sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using
  (degree; source-degree; target-degree; pinchMultiple-class)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableTodaLift using (module Raise)
open import SuspensionComposition using (S; iterate; raise; module Degree)
open import JoinInterchange using (normalize-many)
open import ThreeByThree using (send; Period)
open import NineteenFiveReversal using (F; G; P; Q; X)
open import NineteenHighFive using (Image; high)
open import TodaImageLift using (module At; module Classes)
open Classes using (realize; on-map)
import HigherStems.Toda as Toda
import StableIterate
import TodaCongruence as C
open ST using (∣_∣₂)

d = degree 48 8
B = π'Gr 21 (S 6)
Lower = (x : fst Q) → Period 8 Q x →
  T.∥ Σ[ v ∈ fst B ] Period 8 B v × (fst (iterate 21 6 42) v ≡ x) ∥₁

private
  b = degree 7 8
  up = iterate 7 4 41
  module A = StableIterate.At 7 4 0 refl using (mono; onto)
  module L = At 22 7 7 4

  abstract
    mark : ∣ raise 7 7 41 b ∣₂ ≡ ∣ d ∣₂
    mark = cong ∣_∣₂ (sym (normalize-many 7 7 41 b))
      ∙ Degree.preserves 7 41 b (pos 8) (sym (pinchMultiple-class 7 8 (idfun∙ (S 7))))
      ∙ pinchMultiple-class 48 8 (idfun∙ (S 48))

    right : (v : S 21 →∙ S 6) → Period 8 B ∣ v ∣₂ →
      ∣ b ∘∙ suspMap 21 v ∣₂ ≡ 1π' 23
    right v p = target-degree v 8 ∙ send {n = 8} (iterate 21 6 1) ∣ v ∣₂ p

Small = π'Gr 7 (S 4)
Bottom₅ = π'Gr 23 (S 4)
private module Bottom = GroupStr (snd Bottom₅)
private module Top = GroupStr (snd X)
Pick : (fst X → Type₀) → Type₀
Pick Goal = (u : S 7 →∙ S 4) (v : S 21 →∙ S 6) →
  Period 8 Small ∣ u ∣₂ → Period 8 B ∣ v ∣₂ →
  T.∥ Σ[ z ∈ fst Bottom₅ ] Toda.Bracket.Member u b (suspMap 21 v) z × Goal (fst high z) ∥₁

module Using (Goal : fst X → Type₀) (prop : (x : fst X) → isProp (Goal x))
  (inverse : (x : fst X) → Goal x → Goal (Top.inv x))
  (pick : Pick Goal) where
  module From (lowering : Lower) (f : F) (g : G) (p : Period 8 P ∣ f ∣₂) (q : Period 8 Q ∣ g ∣₂)
      (x : fst X) (unique : (y : fst X) → Toda.Bracket.Member f d g y → y ≡ x) where
    private
      module Step (u : S 7 →∙ S 4) (a : raise 7 4 41 u ≡ f) where
        abstract
          left : Period 8 Small ∣ u ∣₂
          left = A.mono 41 _ (homPresℤ· up ∣ u ∣₂ (pos 8)
            ∙ cong (pos 8 ℤ[ P ]·_) (on-map 7 4 41 u ∙ cong ∣_∣₂ a) ∙ p)

          adjust : (v : S 21 →∙ S 6) → fst (iterate 21 6 42) ∣ v ∣₂ ≡ ∣ g ∣₂ →
            (w : π' 24 (S 4)) → Toda.Bracket.Member
              (raise 7 4 41 u) (raise 7 7 41 b) (raise 22 7 41 (suspMap 21 v)) (fst high w) →
            fst high w ≡ x
          adjust v e w m = unique (fst high w)
            (C.At.respects (raise 7 4 41 u) f (raise 7 7 41 b) d (raise 22 7 41 (suspMap 21 v)) g
              (cong ∣_∣₂ a) mark (sym (on-map 22 7 41 (suspMap 21 v)) ∙ e) (fst high w) m)

          read : (v : S 21 →∙ S 6) → Period 8 B ∣ v ∣₂ →
            fst (iterate 21 6 42) ∣ v ∣₂ ≡ ∣ g ∣₂ → Goal x
          read v r e = T.rec (prop x) (λ { (z , t , good) →
            let w = Bottom.inv z
                m = subst (Raise.Br.Member u b (suspMap 21 v) 41)
                  (sym (IsGroupHom.presinv (snd high) z)) (Raise.odd u b (suspMap 21 v) 20 z t)
            in subst Goal (adjust v e w m)
                 (subst Goal (sym (IsGroupHom.presinv (snd high) z)) (inverse (fst high z) good)) })
              (pick u v left r)

          descend : (v : fst B) → Period 8 B v → fst (iterate 21 6 42) v ≡ ∣ g ∣₂ → Goal x
          descend = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → prop x)) read

    abstract
      result : Goal x
      result = T.rec2 (prop x) (λ { (u , a) (v , r , e) → Step.descend u a v r e })
        (realize 7 4 41 f (A.onto 41 _)) (lowering ∣ g ∣₂ q)

import NineteenHighFive as High
private
  abstract
    base : Pick Image
    base u v p q = T.map (λ { (z , t) → z , t , T.∣ z , refl ∣₁ })
      (Toda.Bracket.from-null-classes u b (suspMap 21 v) (source-degree 7 8 u ∙ p) (right v q))
module By = Using.From Image (λ _ → T.squash₁) High.inverse base
