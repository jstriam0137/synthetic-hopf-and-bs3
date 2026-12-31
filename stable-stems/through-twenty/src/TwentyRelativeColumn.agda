{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeColumn where

-- The only row affected by the sixth axis is Sq¹ in degree 61.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-+ˡ; ≤-refl)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
open import HopfInvariantOne.Geometry.SteenrodConnecting using
  (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; SqRed⁺-standard-suspension)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import SteenrodChains using (shift; Chain; _#_)
open import TwentyRelativeDomain using (P; R)
open import AdamsTerms using (H; module At)
open import FreeSteenrodLayer using (module Layer)
import RestrictRow
open ST using (∣_∣₂)
open IsGroupHom using (pres1; pres·)

module E = Layer P 42
module U = LES.Suspension ℤ/2
private
  module R = At.R E.L
  module Row (u : ℕ) = RestrictRow.AtLayer P 41 u
  tail : Chain → Chain
  tail [] = []
  tail (a ∷ l) = l

  abstract
    one : E.term 19 (6 # (1 ∷ [])) ≡ SqRed⁺ 61 1 (E.fundamental 6)
    one = R.faithful 62 _ _ (E.C.actual 19 (6 # (1 ∷ [])) refl
      ∙ sym (R.square 61 1 (E.fundamental 6)))

module On (D : Pointed₀) (small : (i : ℕ) → 2 + i < 60 → (a : fst (H D (2 + i))) → a ≡ 0ₕ∙ _)
    (x : fst (H D 60)) where
  S = Susp∙ (typ D)
  private
    abstract
      low : (i : ℕ) → shift P i < 18 → (a : fst (H S (43 + shift P i))) → a ≡ 0ₕ∙ _
      low i bound a = sym (W.up-down {A = D} a)
        ∙ cong (fst (W.up {A = D})) (small (40 + shift P i) (<-+ˡ {k = 42} bound)
          (fst (W.down {A = D}) a))
        ∙ pres1 (snd (W.up {A = D}))
        where module W = U (42 + shift P i)

  module With (a : S →∙ E.factors (6 , tt)) (e : ∣ a ∣₂ ≡ fst (U.up 60 {A = D}) x) where
    private
      axis : (i : E.Idx) → S →∙ E.factors i
      axis (6 , _) = a
      axis _ = const∙ _ _

    v : S →∙ E.L
    v = evaluation {L = E.coordinates} axis

    private
      module A = AbGroupStr (snd (H S 64))
      r = coHomFun∙ {G = ℤ/2} 64 v
      abstract
        each : coHomFun∙ 61 v (E.fundamental 6) ≡ fst (U.up 60 {A = D}) x
        each = cong (coHomFun∙ 61 v) (E.reads (6 , tt))
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 61) refl) ∙ e

        off : coHomFun∙ 63 v (E.fundamental 5) ≡ 0ₕ∙ 63
        off = cong (coHomFun∙ 63 v) (E.reads (5 , tt))
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 63) refl)

        leading : r (E.term 21 (5 # (1 ∷ []))) ≡ A.0g
        leading = cong r letter ∙ SqRed⁺-natural 63 1 v (E.fundamental 5)
          ∙ cong (SqRed⁺ 63 1) off ∙ pres1 (snd (SqRed⁺Hom {A = S} 63 1))
          where
          letter : E.term 21 (5 # (1 ∷ [])) ≡ SqRed⁺ 63 1 (E.fundamental 5)
          letter = R.faithful 64 _ _ (E.C.actual 21 (5 # (1 ∷ [])) refl
            ∙ sym (R.square 63 1 (E.fundamental 5)))

    abstract
      three : coHomFun∙ 61 v (E.expression 18 (R 3)) ≡ 0ₕ∙ 61
      three = Row.On.vanishes 18 18 ≤-refl {S} low v (R 3) tt

      four : coHomFun∙ 62 v (E.expression 19 (R 4)) ≡ fst (U.up 61 {A = D}) (SqRed⁺ 60 1 x)
      four = Row.On.leading 19 18 (1 , refl) {S} low v (6 # (1 ∷ [])) (tail (R 4)) tt
        ∙ cong (coHomFun∙ 62 v) one ∙ SqRed⁺-natural 61 1 v (E.fundamental 6)
        ∙ cong (SqRed⁺ 61 1) each ∙ SqRed⁺-standard-suspension {A = D} 60 1 x

      five : coHomFun∙ 64 v (E.expression 21 (R 5)) ≡ 0ₕ∙ 64
      five = pres· (snd (coHomHom∙ {G = ℤ/2} 64 v)) (E.term 21 (5 # (1 ∷ [])))
        (E.expression 21 (tail (R 5))) ∙ cong₂ A._+_ leading
          (Row.On.vanishes 21 18 (3 , refl) {S} low v (tail (R 5)) tt) ∙ A.+IdL _
