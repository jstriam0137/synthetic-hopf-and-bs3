{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HopfFiveNormalized where

-- A directly usable normalized test on the Hopf cone.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.GroupStructure using (-ₕ_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Projection using (Projection; SphereFibre)
open import StemSeven.HopfFiveTest public using (Operation; Target)
import StemSeven.HopfFiveTest as Test
import StemSeven.FiveTop as Top
import StemSeven.TorsionTransfer as TT

module On (h : Projection) (s : SphereFibre h) where
  open Test.On h public using (C; α; apply; Witness; Difference; detects; stable; at-five; stable-at-five)
  open Top.On h s public using (B; module H; top; order; nonzero; unit)
  difference : Operation → fst B
  difference q = H._·_ (apply q α) (H.inv (apply q (-ₕ α)))

  abstract
    evaluate : (q : Operation) (k : ℕ) → TT.Inverse 5 k →
      difference q ≡ pos k ℤ[ B ]· top → Witness
    evaluate q k inv p = PT.∣ q , (λ e → unit k inv
      (sym p ∙ cong (H._· (H.inv (apply q (-ₕ α)))) e ∙ H.·InvR _)) ∣₁

    normalized : (q : Operation) → apply q α ≡ top → apply q (-ₕ α) ≡ H.inv top → Witness
    normalized q p r = PT.∣ q , (λ e → unit 2 (TT.two 2)
      (cong (H._·_ top) (H.·IdR top ∙ sym p ∙ e ∙ r) ∙ H.·InvR _)) ∣₁
