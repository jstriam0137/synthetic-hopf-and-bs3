{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesAxisSeparation where

-- The third cell detects the relative class even modulo all
-- suspensions from S⁴. Its residue class has exact order three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import StemSeven.JamesInteger using (project)
import StemSeven.JamesReading as J
open import SevenFibreHopf using (module Adj)
open import TenthSuspensions using (A)
open import TenthImage using (E₄)
open import FiveImage using (q; ν₁₁; z; H; Fibre; sphere; read)
open import JamesRelativeAxis using (V; w; forget)
import JamesConeExtension
import JamesAxisCone
import JamesBottom

eight : fst (A 5) → fst (A 5)
eight y = pos 8 ℤ[ A 5 ]· y

private
  open IsGroupHom
  module A₅ = GroupStr (snd (A 5))
  module A₄ = GroupStr (snd (A 4))
  module U = GroupStr (snd Fibre)
  module C = GroupStr (snd H)
  module R = J.M.InDegree 13
  module D = Adj (S₊∙ 4) 13
  word = π'∘∙Hom 13 J.read-word
  letter = π'∘∙Hom 13 J.bottom

  abstract
    agrees : (x : fst Fibre) → fst read x ≡ fst D.up (fst word (fst forget x))
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong (fst D.up) (cong ∣_∣₂
      (cong (J.M.read ∘∙_) (cong (_∘∙ f) (ΣPathP (refl , lUnit (snd project)))
        ∙ ∘∙-assoc J.identity (fst , refl) f) ∙ sym (∘∙-assoc J.M.read J.identity ((fst , refl) ∘∙ f))))

    bottom : (y : fst (A 4)) → fst read (fst letter y) ≡ fst E₄ y
    bottom y = cong (fst R.realize) (agree y) ∙ R.realize-bottom y
      where
      agree : (v : fst (A 4)) → fst (π'∘∙Hom 13 project) (fst letter v) ≡ fst (J.M.Q.A→B 13) v
      agree = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
        (sym (∘∙-assoc project J.bottom f) ∙ cong (_∘∙ f) (ΣPathP (refl , sym (lUnit _))))

    collapsed : (y : fst (A 4)) → isInKer q (fst letter y)
    collapsed = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (constantPointed≡ _ (funExt λ u → sym (P.push (fst f u))))

    period : pos 24 ℤ[ H ]· z ≡ 1π' 14
    period = sym (homPresℤ· sphere ∣ ν₁₁ ∣₂ (pos 24))
      ∙ cong (fst sphere) (Chart.period 23 V (third-stem 6) ∣ ν₁₁ ∣₂) ∙ pres1 (snd sphere)

    three : pos 3 ℤ[ H ]· w ≡ 1π' 14
    three = sym (multiply H z 3 16) ∙ multiply H z 2 24
      ∙ cong (pos 2 ℤ[ H ]·_) period ∙ rUnitℤ· H (pos 2)

abstract
  nonzero : (x : fst Fibre) → fst q x ≡ w → ¬ isInKer read x
  nonzero x p h = JamesAxisCone.survives x p (JamesConeExtension.kernel (fst forget x)
    (sym (Iso.ret (fst D.adj) _) ∙ cong (fst D.down) (sym (agrees x) ∙ h) ∙ pres1 (snd D.down)))

  outside : (x : fst Fibre) → fst q x ≡ w → ¬ isInIm E₄ (fst read x)
  outside x p image = T.rec isProp⊥ (λ { (y , e) →
    nonzero (x U.· fst letter (A₄.inv y))
      (pres· (snd q) _ _ ∙ cong₂ C._·_ p (collapsed (A₄.inv y)) ∙ C.·IdR _)
      (pres· (snd read) _ _ ∙ cong (fst read x A₅.·_)
        (bottom (A₄.inv y) ∙ presinv (snd E₄) y ∙ cong A₅.inv e) ∙ A₅.·InvR _) }) image

  triple : (x : fst Fibre) → fst q x ≡ w → isInIm E₄ (pos 3 ℤ[ A 5 ]· fst read x)
  triple x p = subst (isInIm E₄) (homPresℤ· read x (pos 3))
    (JamesBottom.desuspend (pos 3 ℤ[ Fibre ]· x)
      (homPresℤ· q x (pos 3) ∙ cong (pos 3 ℤ[ H ]·_) p ∙ three))

  separated : (x : fst Fibre) → fst q x ≡ w → ¬ isInIm E₄ (eight (fst read x))
  separated x p image = outside (pos 2 ℤ[ Fibre ]· (pos 8 ℤ[ Fibre ]· x))
    (homPresℤ· q _ (pos 2) ∙ cong (pos 2 ℤ[ H ]·_)
      (homPresℤ· q x (pos 8) ∙ cong (pos 8 ℤ[ H ]·_) p)
      ∙ snd (inverse 3 8 2 5 refl) H w three)
    (T.map (λ { (y , e) → pos 2 ℤ[ A 4 ]· y , homPresℤ· E₄ y (pos 2)
      ∙ cong (pos 2 ℤ[ A 5 ]·_) (e ∙ sym (homPresℤ· read x (pos 8)))
      ∙ sym (homPresℤ· read _ (pos 2)) }) image)

  survives : (x : fst Fibre) → fst q x ≡ w → ¬ (eight (fst read x) ≡ A₅.1g)
  survives x p h = separated x p T.∣ A₄.1g , pres1 (snd E₄) ∙ sym h ∣₁

  translated : (x : fst Fibre) → fst q x ≡ w → (y : fst (A 5)) → isInIm E₄ y →
    ¬ isInIm E₄ (eight (fst read x) A₅.· y)
  translated x p y a b = separated x p (T.map2 (λ { (u , e) (v , t) →
    v A₄.· A₄.inv u , pres· (snd E₄) _ _ ∙ cong₂ A₅._·_ t (presinv (snd E₄) _ ∙ cong A₅.inv e)
      ∙ sym (A₅.·Assoc _ y _) ∙ cong (eight (fst read x) A₅.·_) (A₅.·InvR y) ∙ A₅.·IdR _ }) a b)
