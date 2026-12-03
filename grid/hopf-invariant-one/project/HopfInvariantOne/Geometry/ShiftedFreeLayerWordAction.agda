{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedFreeLayerWordAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationWordAction as Evaluate
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Slot
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red

module At (X : Pointed₀) (k e : ℕ) (small : e < suc k) (t : ℕ) (out : suc k + e ≡ t) (θ : A.BasisWord e) where
  private
    n = suc k
    w = θ .fst
    a = Op.At.Sum.basis e θ .fst true
    H : ℕ → Type₀
    H d = coHomRed d ℤ/2 X
    K = EM∙ ℤ/2 n
    U : ℕ → Type₀
    U d = coHomRed d ℤ/2 K
    u : U n
    u = Slot.Shift.u n t
    raw : U (Red.output n w)
    raw = Red.At.reduced-word K n w u
    q = Word.output-degree n w ∙ cong (n +_) (θ .snd .snd)
    module O = Act.At k e small a using (module On; natural)
    module V = Evaluate.At.Basis k e small θ using (acts)
    act : H n → H t
    act z = subst H out (O.On.action X .fst z)
    at-absolute : (f : X →∙ K) (eq : n + W.degree w ≡ t) →
      act ST.∣ f ∣₂ ≡ coHomFun∙ t f (Slot.Shift.word n t (w , θ .snd .fst , eq))
    at-absolute f eq = cong (subst H out) (cong (O.On.action X .fst) (cong ST.∣_∣₂ (sym (∘∙-idʳ f)))
      ∙ O.natural f u ∙ cong (coHomFun∙ (n + e) f) (V.acts K u))
      ∙ sym (Evaluate.Pull.cast f out (subst U q raw))
      ∙ cong (coHomFun∙ t f) (sym (substComposite U q out raw)
        ∙ cong (λ p → subst U p raw) (isSetℕ _ _ (q ∙ out) (Word.output-degree n w ∙ eq)))
  abstract
    evaluate : (m : ℕ) (align : n ≡ m) (f : X →∙ EM∙ ℤ/2 m) (eq : m + W.degree w ≡ t) →
      act (subst H (sym align) ST.∣ f ∣₂) ≡ coHomFun∙ t f (Slot.Shift.word m t (w , θ .snd .fst , eq))
    evaluate m align = J (λ m align → (f : X →∙ EM∙ ℤ/2 m) (eq : m + W.degree w ≡ t) →
        act (subst H (sym align) ST.∣ f ∣₂) ≡ coHomFun∙ t f (Slot.Shift.word m t (w , θ .snd .fst , eq)))
      (λ f eq → cong act (substRefl {B = H} ST.∣ f ∣₂) ∙ at-absolute f eq) align
