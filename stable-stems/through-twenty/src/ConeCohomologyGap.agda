{-# OPTIONS --safe --cubical --guardedness #-}
module ConeCohomologyGap where

-- Between the two cells, ordinary cohomology vanishes with any coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

module On (A : AbGroup ℓ-zero) (b t : ℕ) (f : S₊ t → S₊ b) where
  C = P.cofib f

  abstract
    null : (n : ℕ) → isConnected (2 + b) (EM A n) → isOfHLevel (2 + t) (EM A n) →
      (u : coHom n A C) → u ≡ 0ₕ n
    null n c l = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
      T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (funExt (go v p)))
        (Dim.sphere b (λ x → v (P.inr x) ≡ 0ₖ n)
          (λ x → isConnectedPath (suc b) c _ _))
      where
      go : (v : C → EM A n) → ((x : S₊ b) → v (P.inr x) ≡ 0ₖ n) →
        (y : C) → v y ≡ 0ₖ n
      go v p = h
        where
        w : S₊ t → v (P.inl tt) ≡ 0ₖ n
        w x = cong v (P.push x) ∙ p (f x)
        r : (x : S₊ t) → w (ptSn t) ≡ w x
        r x = cong (Tr.rec (isOfHLevelPath' (suc t) l _ _) w)
          (isContr→isProp (sphereConnected t) Tr.∣ ptSn t ∣ₕ Tr.∣ x ∣ₕ)
        h : (y : C) → v y ≡ 0ₖ n
        h (P.inl _) = w (ptSn t)
        h (P.inr x) = p x
        h (P.push x i) = (_◁_ {A = λ j → v (P.push x j) ≡ 0ₖ n} (r x)
          (λ j → compPath-filler' (cong v (P.push x)) (p (f x)) (~ j))) i
