{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodTransport where

-- Compatibility of all homogeneous Steenrod operations with
-- pullback, suspension, and connecting homomorphisms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤-refl)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (module AtClass)
import SteenrodRightOne as Words
import SteenrodShift as Shift

module Along {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) (x : fst (H Y n)) where
  private module U = AtClass Y n x
  private module V = AtClass X n (coHomFun∙ n f x)
  abstract
    natural : (r d : ℕ) → n + r ≡ suc d → (v : fst (Words.V r)) →
      coHomFun∙ (suc d) f (fst (U.act r d) v) ≡ fst (V.act r d) v
    natural r d p = Words.agreement {r = r} {W = H X (suc d)}
      (compGroupHom (U.act r d) (coHomHom∙ _ f)) (V.act r d) on-word
      where
      module W = Shift.On {0} {suc d} {Y} {X} (Shift.pull f (suc d))
      on-word : (t : BasisWord r) → coHomFun∙ _ f (fst (U.act r d) (Words.unit t)) ≡
        fst (V.act r d) (Words.unit t)
      on-word t = cong (coHomFun∙ _ f) (U.on-basis r d t)
        ∙ At.R.faithful X (suc d) _ _
          (W.word n (fst t) (subst (n ≤_) p ≤SumLeft) x (suc d)
            (Stable.output-degree n (fst t) ∙ cong (n +_) (snd (snd t)) ∙ p)
            ≤-refl (U.word r d t) (U.embedded r d p t)
            ∙ sym (V.embedded r d p t))
        ∙ sym (V.on-basis r d t)

module Raise {X Y : Pointed₀} (D : ℕ) (F : Shift.Shift 1 D X Y)
  (n : ℕ) (a : n ≤ D) (x : fst (H X n)) where
  private module U = AtClass X n x
  private module V = AtClass Y (suc n) (fst (fst F n a) x)
  abstract
    natural : (r d : ℕ) → n + r ≡ suc d → (b : suc d ≤ D) (v : fst (Words.V r)) →
      fst (fst F (suc d) b) (fst (U.act r d) v) ≡ fst (V.act r (suc d)) v
    natural r d p b = Words.agreement {r = r} {W = H Y (2 + d)}
      (compGroupHom (U.act r d) (fst F _ b)) (V.act r (suc d)) on-word
      where
      module W = Shift.On {1} {D} {X} {Y} F
      on-word : (t : BasisWord r) → fst (fst F (suc d) b) (fst (U.act r d) (Words.unit t)) ≡
        fst (V.act r (suc d)) (Words.unit t)
      on-word t = cong (fst (fst F _ b)) (U.on-basis r d t)
        ∙ At.R.faithful Y (2 + d) _ _
          (W.word n (fst t) a x (suc d)
            (Stable.output-degree n (fst t) ∙ cong (n +_) (snd (snd t)) ∙ p)
            b (U.word r d t) (U.embedded r d p t)
            ∙ sym (V.embedded r (suc d) (cong suc p) t))
        ∙ sym (V.on-basis r (suc d) t)

suspend : (X : Pointed₀) (D : ℕ) → Shift.Shift 1 D X (Susp∙ (typ X))
fst (suspend X D) d h = LES.Suspension.up ℤ/2 d
snd (suspend X D) d i a b x = cong (fst (At.R.embed (Susp∙ (typ X)) (suc (d + i))))
  (sym (Sq.SqRed⁺-standard-suspension d i x))
  ∙ At.R.square (Susp∙ (typ X)) (suc d) i _

connecting : {X Y : Pointed₀} (f : X →∙ Y) (D : ℕ) → Shift.Shift 1 D X (cofib∙ (fst f))
fst (connecting f D) d h = LES.Sequence.connecting f ℤ/2 d
snd (connecting f D) d i a b x = cong (fst (At.R.embed (cofib∙ (fst f)) (suc (d + i))))
  (sym (Sq.Connecting.Sq-connecting f d i x))
  ∙ At.R.square (cofib∙ (fst f)) (suc d) i _
