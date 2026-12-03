{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialAddition where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomHom; coHomRedGr; coHomHom∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.EMBottomProductAxes as Axes
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R

-- A natural group law on represented cohomology with specified zero is
-- determined in positive degree by its restrictions to the two axes.
module Operation (G : AbGroup ℓ-zero) (d : ℕ) where
  X : Type₀ → AbGroup ℓ-zero
  X = coHomGr d G
  Y = EM G d
  Y² = Y × Y
  pr : X Y² .fst
  pr = ST.∣ fst ∣₂
  qr : X Y² .fst
  qr = ST.∣ snd ∣₂
  module Given (V : Type₀ → AbGroup ℓ-zero) (r : (P : Type₀) → X P .fst ≃ V P .fst)
    (vmap : {P Q : Type₀} (f : P → Q) → AbGroupHom (V Q) (V P))
    (natural : {P Q : Type₀} (f : P → Q) (x : X Q .fst)
       → vmap f .fst (r Q .fst x) ≡ r P .fst (coHomFun d f x))
    (zero : (P : Type₀) → r P .fst (AbGroupStr.0g (X P .snd)) ≡ AbGroupStr.0g (V P .snd)) where
    private
      module H (P : Type₀) = AbGroupStr (X P .snd)
      module W (P : Type₀) = AbGroupStr (V P .snd)
    op : (P : Type₀) → X P .fst → X P .fst → X P .fst
    op P x y = invEq (r P) (W._+_ P (r P .fst x) (r P .fst y))
    natural-op : {P Q : Type₀} (f : P → Q) (x y : X Q .fst)
      → coHomFun d f (op Q x y) ≡ op P (coHomFun d f x) (coHomFun d f y)
    natural-op {P} {Q} f x y = isoFunInjective (equivToIso (r P)) _ _
      (sym (natural f (op Q x y)) ∙ cong (vmap f .fst) (secEq (r Q) _)
        ∙ IsGroupHom.pres· (vmap f .snd) _ _ ∙ cong₂ (W._+_ P) (natural f x) (natural f y)
        ∙ sym (secEq (r P) _))
    private
      on-right : {P : Type₀} (x : X P .fst) → op P x (H.0g P) ≡ x
      on-right {P} x = cong (invEq (r P)) (cong (W._+_ P (r P .fst x)) (zero P) ∙ W.+IdR P _) ∙ retEq (r P) x
      on-left : {P : Type₀} (x : X P .fst) → op P (H.0g P) x ≡ x
      on-left {P} x = cong (invEq (r P)) (cong (λ y → W._+_ P y (r P .fst x)) (zero P) ∙ W.+IdL P _) ∙ retEq (r P) x
    class = op Y² pr qr
    sum = H._+_ Y² pr qr
    left : Y → Y²
    left a = a , pt (EM∙ G d)
    right : Y → Y²
    right a = pt (EM∙ G d) , a
    left-law : coHomFun d left class ≡ coHomFun d left sum
    left-law = natural-op left pr qr ∙ on-right ST.∣ (λ x → x) ∣₂
      ∙ sym (H.+IdR Y _) ∙ sym (IsGroupHom.pres· (coHomHom d left .snd) pr qr)
    right-law : coHomFun d right class ≡ coHomFun d right sum
    right-law = natural-op right pr qr ∙ on-left ST.∣ (λ x → x) ∣₂
      ∙ sym (H.+IdL Y _) ∙ sym (IsGroupHom.pres· (coHomHom d right .snd) pr qr)
    additive : class ≡ sum → (P : Type₀) (x y : X P .fst) →
      r P .fst (H._+_ P x y) ≡ W._+_ P (r P .fst x) (r P .fst y)
    additive universal P = ST.elim2 (λ _ _ → isProp→isSet (W.is-set P _ _)) λ f g →
      let h : P → Y²
          h p = f p , g p
      in cong (r P .fst) (sym (IsGroupHom.pres· (coHomHom d h .snd) pr qr)
           ∙ cong (coHomFun d h) (sym universal) ∙ natural-op h pr qr)
        ∙ secEq (r P) _

module At (G : AbGroup ℓ-zero) (s t : ℕ) where
  module O = Operation G t
  module A (P : Type₀) = R.Cohomology P G s t using (module R; radial; radial-zero)
  V : Type₀ → AbGroup ℓ-zero
  V P = coHomRedGr (s + t) G (cofib∙ (A.R.e P))
  vmap : {P Q : Type₀} (f : P → Q) → AbGroupHom (V Q) (V P)
  vmap f = coHomHom∙ (s + t) (R.Natural.F.rename f G s t)
  module Law = O.Given V A.radial vmap (λ f → R.Natural.pullback f G s t) A.radial-zero

module Positive (G : AbGroup ℓ-zero) (s n : ℕ) where
  module A = At G s (suc n)
  module L = A.Law
  actual : (P : Type₀) → AbGroupEquiv (coHomGr (suc n) G P) (A.V P)
  actual P .fst = A.A.radial P
  actual P .snd = makeIsGroupHom (L.additive (Axes.At.detect G n L.class L.sum L.left-law L.right-law) P)
