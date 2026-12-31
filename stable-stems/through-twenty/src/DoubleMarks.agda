{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DoubleMarks where

-- Record an iterated doubling together with the observation at
-- each stage. The computation can be read in any target group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import DyadicPowers using (module Op)
open import TowerImage using (Zero)
open import DyadicPowers using (dyadic)
import TowerDoubleLift
import AdamsDoubleReadout
open IsGroupHom

module At (k : ℕ) {G : Group₀} where
  module A = AdamsDoubleReadout.At k
  module H = TowerDoubleLift.At k using (Step; W)
  open H using (W)
  open A using (S; Reads; Hit)

  Mark : {X : Pointed₀} → GroupHom (W X) G → coHomRed (2 + k) ℤ/2 X → ℕ → fst G → Type
  Mark {X} f a n x = T.∥ Σ[ u ∈ (S →∙ X) ] Reads u a × (fst f ST.∣ u ∣₂ ≡ dyadic G n x) ∥₁

  abstract
    begin : {X : Pointed₀} (f : GroupHom (W X) G) (a : coHomRed (2 + k) ℤ/2 X) →
      Hit X a → T.∥ Σ[ x ∈ fst G ] Mark {X} f a 0 x ∥₁
    begin f a = T.map (λ { (u , nz) → fst f ST.∣ u ∣₂ , T.∣ u , nz , refl ∣₁ })

    step : {X Y : Pointed₀} (p : GroupHom (W Y) (W X)) (f : GroupHom (W X) G)
      (a : coHomRed (2 + k) ℤ/2 X) (b : coHomRed (2 + k) ℤ/2 Y) →
      H.Step {X} {Y} p a b → (n : ℕ) (x : fst G) → Mark {X} f a n x →
      Mark {Y} (compGroupHom p f) b (suc n) x
    step p f a b go n x = T.rec T.squash₁ (λ { (u , nz , e) →
      T.map (λ { (v , live , d) → v , live ,
        cong (fst f) d ∙ pres· (snd f) ST.∣ u ∣₂ ST.∣ u ∣₂ ∙ cong (Op.twice G) e })
          (go u nz) })

module Last {A B G : Group₀} (p : GroupHom B A) (f : GroupHom A G) where
  abstract
    ends : ((x : fst A) → isInIm p (Op.twice A x)) → Zero (compGroupHom p f) →
      (x : fst A) → Op.twice G (fst f x) ≡ Op.1g G
    ends next z x = sym (pres· (snd f) x x) ∙ T.rec (Op.is-set G _ _)
      (λ a → cong (fst f) (sym (snd a)) ∙ z (fst a)) (next x)
