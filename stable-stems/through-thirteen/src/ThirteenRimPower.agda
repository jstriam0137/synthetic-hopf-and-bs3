{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenRimPower where

-- In degree 17 the James fibre is covered, after multiplication
-- by eight, by the two low axes. On a suspension the quaternionic
-- coordinate vanishes, so the resulting wedge class is killed by 32.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import RimPairConnected using (F; module Pair)
open import RimSphere using (module M)
import StemSeven.JamesReading as J
open import MixedSeventeen using (module MixedExcision)
open MixedExcision using (b)
open import FourthReflection using (enter; E₃; G; D)
open import RimSeventeen using (tail; top)
open import ThreeByThree using (Period)
open import AlphaBetaRise using (module Four)
import FibreSeventeen
import RimPairProjection
open IsGroupHom

private
  change = π'∘∙Hom 16 J.identity
  i = M.Q.A→B 16
  p = M.Q.fib→A 16
  abstract
    via : (x : fst G) → fst i x ≡ fst change (fst enter x)
    via = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (cong (_∘∙ u) (ΣPathP (refl , lUnit (snd M.bottom)))
        ∙ ∘∙-assoc J.identity b u)

  module At (v : S₊∙ 10 →∙ F) (cover : FibreSeventeen.Covers v) where
    module A = RimPairProjection.On v
    abstract
      bound : (x : fst D) (y : π' 17 F) → fst p y ≡ fst E₃ x →
        Period 32 G (fst E₃ (pos 8 ℤ[ D ]· x))
      bound x y e = T.rec (ST.squash₂ _ _) (λ { (w , t) →
        let r = cong (fst p) t ∙ homPresℤ· p y (pos 8)
                  ∙ cong (pos 8 ℤ[ G ]·_) e ∙ sym (homPresℤ· E₃ x (pos 8))
        in subst (Period 32 G) r
          (A.annihilate w (cong (fst top) r ∙ cong fst (tail (pos 8 ℤ[ D ]· x)))) })
        (cover y)

abstract
  period : (x : fst D) → isInKer enter (fst E₃ x) → Period 32 D (pos 8 ℤ[ D ]· x)
  period x z = Four.injective _ (cong (fst Four.∂)
    (homPresℤ· E₃ (pos 8 ℤ[ D ]· x) (pos 32)
      ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) → T.rec (ST.squash₂ _ _)
        (λ { (y , e) → At.bound v t x y e }) (M.Q.Ker-A→B⊂Im-fib→A 16 (fst E₃ x)
          (via (fst E₃ x) ∙ cong (fst change) z ∙ pres1 (snd change))) })
        FibreSeventeen.cover) ∙ pres1 (snd Four.∂))
