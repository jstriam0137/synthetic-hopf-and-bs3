{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CorrectedMultiple where

-- A multiple can be moved into the kernel when its image is the
-- product of a lower class that lifts, and the lift is killed by
-- that same multiple. The preimage is only needed propositionally.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (Period)
open IsGroupHom

module Along {A B G H : Group₀} (c : Comm G)
  (e : GroupHom A B) (f : GroupHom G H)
  (a : GroupHom A G) (b : GroupHom B H)
  (square : (x : fst A) → fst f (fst a x) ≡ fst b (fst e x))
  (onto : isSurjective e) (n : ℕ)
  (small : (x : fst A) → Period n G (fst a x)) where
  private
    module X = GroupStr (snd G)
    module Y = GroupStr (snd H)
    t = Torsion.scale G c n

  abstract
    correct : (v : fst G) → isInIm b (fst f v) →
      T.∥ Σ[ u ∈ fst G ] (fst t u ≡ fst t v) × isInKer f u ∥₁
    correct v q = T.rec T.squash₁ (λ { (z , p) → T.map
      (λ { (x , r) → v X.· X.inv (fst a x) ,
        pres· (snd t) v _ ∙ cong (fst t v X.·_)
          (presinv (snd t) (fst a x) ∙ cong X.inv (small x) ∙ GroupTheory.inv1g G) ∙ X.·IdR _ ,
        pres· (snd f) v _ ∙ cong (fst f v Y.·_)
          (presinv (snd f) (fst a x) ∙ cong Y.inv (square x ∙ cong (fst b) r ∙ p)) ∙ Y.·InvR _ })
      (onto z) }) q
