{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ExactCyclicLift where

-- Split a short exact sequence by a lift of a cyclic generator
-- of the same order. Keep the kernel and quotient coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm)
open import ChosenCharts using (C)
open import ThreeByThree using (Period)
import MarkedLift
open IsGroupHom

module Image {K A B : Group₀} (i : GroupHom K A) (p : GroupHom A B)
  (mono : isInjective i) (zero : (x : fst K) → isInKer p (fst i x))
  (exact : (x : fst A) → isInKer p x → isInIm i x) where
  private
    embed : GroupHom K (kerGroup p)
    fst embed k = fst i k , zero k
    snd embed = makeIsGroupHom λ k l → kerGroup≡ p (pres· (snd i) k l)

  kernel : GroupEquiv K (kerGroup p)
  kernel = BijectionIsoToGroupEquiv (bijIso embed (λ k t → mono k (cong fst t))
    (λ x → T.map (λ { (k , t) → k , kerGroup≡ p t }) (exact (fst x) (snd x))))

  module Split (c : Comm A) (m : ℕ) (let n = suc (suc m)) (e : GroupEquiv (C n) B)
    (x : fst A) (small : Period n A x) (mark : fst p x ≡ fst (fst e) fone) where
    open MarkedLift.Split c p kernel m e x small mark public using (chart; projection; first; last)
