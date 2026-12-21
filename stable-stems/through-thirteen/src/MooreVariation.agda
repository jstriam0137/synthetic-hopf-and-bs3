{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreVariation where

-- Passing to the Moore coextension loses no information about
-- components of the right-hand nullhomotopy in this degree.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; retEq; fiber)
open import Cubical.Foundations.Pointed using (const∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit)
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import NinthStemCandidate using (left; middle; right; module Bracket)
open import MooreEta
open import MooreEtaIso using (included; equivalence; member)
open import MooreLiftChoice using (Lifts)
import HigherStems.TodaNullVariation as V
import MuVariation
open IsGroupHom
open isEquiv

Systems = ST.∥ Bracket.RightNull ∥₂
lift : Bracket.RightNull → Lifts
lift q = ∣ C.coextension q ∣₂ , projects q

private
  module A = GroupStr (snd H)
  module B = GroupStr (snd N)
  module R = V.Adjunct (S₊∙ 19) (S₊∙ 12)
  module U = MuVariation.Right {n = 18} {C = S₊∙ 12} (fst left) middle right
    (isConnectedSubtr 3 9 (sphereConnected 11))
  e = fst equivalence

  abstract
    cancel : (x y : fst H) → fst eta x ≡ fst eta y → x ≡ y
    cancel x y p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

difference : (q r : Bracket.RightNull) → fst D
difference q r = ∣ R.map (sym q ∙ r) ∣₂

abstract
  variation : (q r : Bracket.RightNull) →
    fst (lift r) ≡ fst (lift q) A.· fst include (difference q r)
  variation q r = cancel _ _ (T.rec (B.is-set _ _) (λ p →
    on-lift p r ∙ U.difference p q r
      ∙ cong₂ B._·_ (sym (on-lift p q)) (sym (on-bottom (difference q r)))
      ∙ sym (pres· (snd eta) _ _)) first)

  reflects : (q r : Bracket.RightNull) → fst (lift q) ≡ fst (lift r) →
    ∣ q ∣₂ ≡ ∣ r ∣₂
  reflects q r h = T.rec (ST.squash₂ _ _) (λ p → cong ∣_∣₂
    (rUnit q ∙ cong (q ∙_) (sym p) ∙ assoc q (sym q) r
      ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r)))
    (R.null-loop (sym q ∙ r) (included {difference q r} {GroupStr.1g (snd D)}
      (GroupTheory.·CancelL H (fst (lift q))
        (sym (variation q r) ∙ sym h ∙ sym (A.·IdR _) ∙
          cong (fst (lift q) A.·_) (sym (pres1 (snd include)))))))

isSetLifts : isSet Lifts
isSetLifts = isSetΣSndProp ST.squash₂ (λ _ → ST.squash₂ _ _)

coextend : Systems → Lifts
coextend = ST.rec isSetLifts lift

private
  abstract
    inj : (x y : Systems) → coextend x ≡ coextend y → x ≡ y
    inj = ST.elim2 (λ _ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
      (λ q r p → reflects q r (cong fst p))

    unique : (v : Lifts) → isProp (fiber coextend v)
    unique v (x , p) (y , q) = Σ≡Prop (λ _ → isSetLifts _ _) (inj x y (p ∙ sym q))

    hit : (v : Lifts) → fiber coextend v
    hit (x , p) = T.rec (unique (x , p)) (λ { ((a , q) , h) →
      ∣ q ∣₂ , Σ≡Prop (λ _ → ST.squash₂ _ _) (cancel _ x (on-lift a q ∙ h)) })
      (member x p)

classification : Systems ≃ Lifts
fst classification = coextend
snd classification .equiv-proof v = hit v , unique v (hit v)
