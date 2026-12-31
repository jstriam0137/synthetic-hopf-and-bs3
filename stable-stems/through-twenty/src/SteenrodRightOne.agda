{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodRightOne where

-- The free group on degree-r Steenrod words. The maps right and
-- remove exhibit the exact complex of right multiplication by Sq¹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; zero; snotz)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; compGroupHom; idGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import BinaryFrames using (Two)
import FreeBinaryFamily as Free
import HopfInvariantOne.Algebra.AdmissibleWords
open import AdmissiblePairs
open IsGroupHom

V : ℕ → AbGroup ℓ-zero
V r = Free.Base.Total (BasisWord r)
module G (r : ℕ) = AbGroupStr (snd (V r))
unit : {r : ℕ} → BasisWord r → fst (V r)
unit {r} t = fst (Free.Base.basis (BasisWord r) t) true

module Chart (r : ℕ) = Free.Chart (BasisWord r) (V r) unit idGroupEquiv (λ _ → refl)

agreement : {r : ℕ} {W : AbGroup ℓ-zero} (f g : AbGroupHom (V r) W) →
  ((t : BasisWord r) → fst f (unit t) ≡ fst g (unit t)) → (x : fst (V r)) → fst f x ≡ fst g x
agreement {r} {W} f g = Chart.generate r (λ x → fst f x ≡ fst g x)
  (λ _ → AbGroupStr.is-set (snd W) _ _) (pres1 (snd f) ∙ sym (pres1 (snd g)))
  (λ x y p q → pres· (snd f) _ _ ∙ cong₂ (AbGroupStr._+_ (snd W)) p q ∙ sym (pres· (snd g) _ _))

abstract
  two : (r : ℕ) → Two (V r)
  two r = Chart.generate r (λ z → G._+_ r z z ≡ G.0g r)
    (λ _ → G.is-set r _ _) (G.+IdL r _) plus generator
    where
    double : AbGroupHom (V r) (V r)
    double = addGroupHom (V r) (V r) idGroupHom idGroupHom
    plus : (x y : fst (V r)) → fst double x ≡ G.0g r → fst double y ≡ G.0g r →
      fst double (G._+_ r x y) ≡ G.0g r
    plus x y p q = pres· (snd double) x y ∙ cong₂ (G._+_ r) p q ∙ G.+IdL r _
    generator : (t : BasisWord r) → G._+_ r (unit t) (unit t) ≡ G.0g r
    generator t = let a = Free.Base.basis (BasisWord r) t in
      sym (pres· (snd a) true true) ∙ pres1 (snd a)

typeOf : {r : ℕ} (u : BasisWord r) → Open (fst u) ⊎ Closed (fst u)
typeOf (w , a , _) = classify w a

branch : {r : ℕ} (u : BasisWord r) → Open (fst u) ⊎ Closed (fst u) → fst (V (suc r))
branch u (inl p) = unit (letter u p)
branch {r} u (inr _) = G.0g (suc r)

back : {r : ℕ} (u : BasisWord (suc r)) → Open (fst u) ⊎ Closed (fst u) → fst (V r)
back {r} u (inl _) = G.0g r
back u (inr p) = unit (erase u p)

right : (r : ℕ) → AbGroupHom (V r) (V (suc r))
right r = fst (Chart.extend r (V (suc r)) (two (suc r)) (λ u → branch u (typeOf u)))

remove : (r : ℕ) → AbGroupHom (V (suc r)) (V r)
remove r = fst (Chart.extend (suc r) (V r) (two r) (λ u → back u (typeOf u)))

on-unit : {r : ℕ} (u : BasisWord r) → fst (right r) (unit u) ≡ branch u (typeOf u)
on-unit {r} u = snd (Chart.extend r (V (suc r)) (two (suc r)) (λ u → branch u (typeOf u))) u

undo : {r : ℕ} (u : BasisWord (suc r)) → fst (remove r) (unit u) ≡ back u (typeOf u)
undo {r} u = snd (Chart.extend (suc r) (V r) (two r) (λ u → back u (typeOf u))) u

private
  left : {r : ℕ} (u : BasisWord r) (p : Open (fst u)) →
    fst (remove r) (unit (letter u p)) ≡ unit u
  left {r} u p = undo (letter u p) ∙ read (typeOf (letter u p))
    where
    read : (z : Open (append (fst u)) ⊎ Closed (append (fst u))) →
      back (letter u p) z ≡ unit u
    read (inl q) = Empty.rec (once (fst u) q)
    read (inr q) = cong unit (erase-letter u p q)

  restore : {r : ℕ} (u : BasisWord (suc r)) (q : Closed (fst u)) →
    fst (right r) (unit (erase u q)) ≡ unit u
  restore {r} u (v , e) = on-unit a ∙ read (typeOf a)
    where
    a = erase u (v , e)
    read : (z : Open v ⊎ Closed v) → branch a z ≡ unit u
    read (inl p) = cong unit (basis-path (letter a p) u e)
    read (inr p) = Empty.rec (apart v (subst HopfInvariantOne.Algebra.AdmissibleWords.Admissible (sym e) (fst (snd u))) p)

  pair : {r : ℕ} (u : BasisWord (suc r)) (z : Open (fst u) ⊎ Closed (fst u)) →
    G._+_ (suc r) (fst (right r) (back u z)) (fst (remove (suc r)) (branch u z)) ≡ unit u
  pair {r} u (inl p) = cong₂ (G._+_ (suc r)) (pres1 (snd (right r))) (left u p) ∙ G.+IdL (suc r) _
  pair {r} u (inr q) = cong₂ (G._+_ (suc r)) (restore u q) (pres1 (snd (remove (suc r)))) ∙ G.+IdR (suc r) _

  first : (u : BasisWord 0) (z : Open (fst u) ⊎ Closed (fst u)) →
    fst (remove 0) (branch u z) ≡ unit u
  first u (inl p) = left u p
  first u (inr (v , p)) = Empty.rec (snotz (sym (weight v)
    ∙ cong HopfInvariantOne.Algebra.AdmissibleWords.degree p ∙ snd (snd u)))

abstract
  bottom : isInjective (right 0)
  bottom x h = sym (agreement {r = 0} {W = V 0} (compGroupHom (right 0) (remove 0)) idGroupHom
    (λ t → cong (fst (remove 0)) (on-unit t) ∙ first t (typeOf t)) x)
    ∙ cong (fst (remove 0)) h ∙ pres1 (snd (remove 0))

  contraction : (r : ℕ) (x : fst (V (suc r))) →
    G._+_ (suc r) (fst (right r) (fst (remove r) x))
      (fst (remove (suc r)) (fst (right (suc r)) x)) ≡ x
  contraction r = agreement {r = suc r} {W = V (suc r)} (addGroupHom (V (suc r)) (V (suc r))
      (compGroupHom (remove r) (right r)) (compGroupHom (right (suc r)) (remove (suc r)))) idGroupHom
    (λ t → cong₂ (G._+_ (suc r)) (cong (fst (right r)) (undo t))
        (cong (fst (remove (suc r))) (on-unit t)) ∙ pair t (typeOf t))

  exact : (r : ℕ) (x : fst (V (suc r))) → isInKer (right (suc r)) x →
    fst (right r) (fst (remove r) x) ≡ x
  exact r x h = sym (G.+IdR (suc r) _)
    ∙ cong (G._+_ (suc r) _) (sym (cong (fst (remove (suc r))) h ∙ pres1 (snd (remove (suc r)))))
    ∙ contraction r x
